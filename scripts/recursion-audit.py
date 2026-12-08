#!/usr/bin/env python3
"""List the recursive definitions and datatypes of the Narya sources,
each with the argument the script found that it is acceptable.

Narya checks neither termination, nor productivity, nor strict
positivity. This script is a reading aid for those conditions, not a
checker, and CI does not run it. That it accepts a definition means it
found a candidate argument, not that the definition is sound. It prints
everything it does not accept for reading by hand.

Recursion. For each group of definitions (a def and the ands after it)
that refers to itself, it records every call between members of the
group. An argument of a call is smaller than parameter i when it is a
variable bound under a constructor in a pattern of a match on parameter
i, or on a variable that is itself smaller than parameter i, and it is
no larger when it is parameter i itself. Parentheses in a pattern only
group: k lies one constructor down in suc. k, suc. (k) and (suc. k).
Two more cases count as smaller: suc. v, when v lies at least two
constructors below parameter i, and v.2, the identification bound by a
pattern C. v ⤇ in a match on an identification that is parameter i or
smaller. A recursive group is accepted when every cycle of calls makes
some parameter smaller (the size-change principle of Lee, Jones and
Ben-Amram).

Corecursion. A group is corecursive when some call is the whole value of
a field of a comatch at the head of a definition. It is accepted when no
call stands anywhere else than there or at the head of a body, and the
calls at the head obey the size-change principle, so that every cycle
passes through a field.

Positivity. A datatype is accepted when it occurs in its own
constructors only as the whole type of an argument or of a result,
applied to arguments that do not mention it. A datatype defined together
with other definitions, with and, is printed for reading, since it could
occur in its own constructors through them.

Limits. These make it print definitions that it could have accepted:
- suc. is the only constructor it sees rebuilt; another rebuilt
  argument, such as cons. a p, does not count as smaller;
- it does not look inside other definitions, so an argument computed by
  one, such as nat_pred n, does not count as smaller, and a call through
  a helper that takes a function is not followed;
- it accepts a datatype in its own constructors only as the whole type
  of an argument, so it prints strictly positive ones such as
  (_ : Nat → T) and (_ : List T).
It trusts its own parser, and that limit works the other way: a call
that it misreads can make it accept a definition that does not
terminate. Counting the parentheses of suc. (k) as a constructor did
so until a review found it. Its guards are that it prints any
definition it cannot parse, compares the calls it finds with the
mentions of the group's names, and compares the occurrences of a
datatype in the types it reads with those in its whole declaration.

Tests. In scripts/recursion-audit-tests, flagged.ny holds mistakes that
the pinned Narya accepts: definitions that do not terminate or are not
productive, and datatypes that are not strictly positive. accepted.ny
holds definitions that are acceptable, and helpers.ny what both use.
With --test the script checks that it prints every recursive group and
datatype of flagged.ny, accepts every one of accepted.ny, and that each
definition in these two files is one of them; with --test --list it
also shows its reason for each.

Usage: python3 scripts/recursion-audit.py [--list] [file.ny ...]
       python3 scripts/recursion-audit.py --test [--list]
With no files it reads lib/*.ny and topics/*/*.ny. With --list it also
prints every accepted group and its reason, and every datatype.
"""
import glob
import os
import re
import sys

TOK = re.compile(r"""
 (?P<ws>\s+)
|(?P<sym>↦|⤇|≔|→|∎|←|\(|\)|\[|\]|\{|\}|,|\||:|=)
|(?P<proj>(?:\.[A-Za-z_][A-Za-z0-9_']*)+)
|(?P<num>[0-9]+)
|(?P<cube>[A-Za-z_][A-Za-z0-9_']*\.[0-9]+)
|(?P<id>[A-Za-z_][A-Za-z0-9_']*(?:⁽[^⁾]*⁾)?\.?)
|(?P<other>.)
""", re.X)

STOP = {'in', 'by', 'let', 'match', 'calc', 'and', 'def', '=', '∎'}
ARROWS = ('↦', '⤇')


class Parse(Exception):
    pass


def tokens(src, line0):
    out, line = [], line0
    for m in TOK.finditer(src):
        kind = m.lastgroup
        val = m.group(kind)
        if kind == 'cube':
            kind = 'id'
        if kind != 'ws':
            out.append((kind, val, line))
        line += val.count('\n')
    return out


class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        j = self.i + k
        return self.t[j] if j < len(self.t) else ('eof', '<eof>', -1)

    def next(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, *vals):
        tok = self.next()
        if tok[1] not in vals:
            raise Parse(f'expected {"/".join(vals)} at line {tok[2]}, found {tok[1]}')
        return tok

    def is_binder(self, tok):
        return tok[0] == 'id' and not tok[1].endswith('.') and tok[1] not in STOP

    def lambda_ahead(self):
        j = self.i
        while j < len(self.t) and self.is_binder(self.t[j]):
            j += 1
        return j > self.i and j < len(self.t) and self.t[j][1] in ARROWS

    def term(self):
        tok = self.peek()
        if tok[1] == 'let':
            self.next()
            name = self.next()[1]
            if self.peek()[1] == ':':
                self.next()
                self.term()
            self.expect('≔')
            value = self.term()
            self.expect('in')
            return ('let', name, value, self.term())
        if tok[1] == 'match':
            self.next()
            discs = [self.app(stop_bracket=True)]
            while self.peek()[1] == ',':
                self.next()
                discs.append(self.app(stop_bracket=True))
            self.expect('[')
            if self.peek()[1] == ']':
                self.next()
                return ('match', discs, [])
            if self.peek()[1] == '|':
                self.next()
            branches = self.branches()
            self.expect(']')
            return ('match', discs, branches)
        if tok[1] == 'calc':
            self.next()
            items = [self.term()]
            while self.peek()[1] == '=':
                self.next()
                items.append(self.term())
                self.expect('by')
                if self.peek()[1] == '←':
                    self.next()
                items.append(self.term())
            self.expect('∎')
            return ('seq', items)
        if self.lambda_ahead():
            binders = []
            while self.peek()[1] not in ARROWS:
                binders.append(self.next()[1])
            cube = self.next()[1] == '⤇'
            return ('lam', binders, cube, self.term())
        head = self.app()
        if self.peek()[1] == '→':
            self.next()
            return ('seq', [head, self.term()])
        return head

    def app(self, stop_bracket=False):
        atoms = []
        while True:
            tok = self.peek()
            if tok[0] == 'proj':
                self.next()
                atoms.append(('proj', tok[1]))
            elif tok[0] in ('id', 'num') and tok[1] not in STOP:
                self.next()
                if tok[1] in ('data', 'codata') and self.peek()[1] == '[':
                    self.skip_group('[', ']')
                    atoms.append(('decl',))
                else:
                    atoms.append(('id', tok[1], tok[2]))
            elif tok[1] == '(':
                atoms.append(self.paren('(', ')'))
            elif tok[1] == '{':
                atoms.append(self.paren('{', '}'))
            elif tok[1] == '[' and not stop_bracket:
                atoms.append(self.bracket())
            else:
                break
        if not atoms:
            tok = self.peek()
            raise Parse(f'unexpected {tok[1]} at line {tok[2]}')
        return ('app', atoms)

    def skip_group(self, opener, closer):
        self.expect(opener)
        depth = 0
        while True:
            tok = self.next()
            if tok[0] == 'eof':
                raise Parse('unclosed bracket')
            if tok[1] in '([{':
                depth += 1
            elif tok[1] in ')]}':
                if depth == 0:
                    return
                depth -= 1

    def paren(self, opener, closer):
        self.expect(opener)
        if self.peek()[1] == closer:
            self.next()
            return ('paren', [])
        items = []
        while True:
            if self.peek()[0] == 'id' and self.peek(1)[1] == '≔':
                self.next()
                self.next()
                items.append(self.term())
            else:
                item = self.term()
                if self.peek()[1] == ':':
                    self.next()
                    items.append(('ascr', item, self.term()))
                else:
                    items.append(item)
            if self.peek()[1] == ',':
                self.next()
                continue
            break
        self.expect(closer)
        return ('paren', items)

    def bracket(self):
        self.expect('[')
        if self.peek()[1] == ']':
            self.next()
            return ('mlam', [])
        if self.peek()[1] == '|':
            self.next()
        if self.peek()[0] == 'proj':
            fields = []
            while True:
                name = self.next()[1]
                self.expect(*ARROWS)
                fields.append((name, self.term()))
                if self.peek()[1] == '|':
                    self.next()
                    continue
                break
            self.expect(']')
            return ('comatch', fields)
        branches = self.branches()
        self.expect(']')
        return ('mlam', branches)

    def branches(self):
        out = []
        while True:
            pats, depth = [[]], 0
            while True:
                tok = self.peek()
                if tok[0] == 'eof':
                    raise Parse('unfinished pattern')
                if tok[1] in ARROWS and depth == 0:
                    break
                self.next()
                if tok[1] in '([{':
                    depth += 1
                elif tok[1] in ')]}':
                    depth -= 1
                if tok[1] == ',' and depth == 0:
                    pats.append([])
                    continue
                pats[-1].append(tok)
            cube = self.next()[1] == '⤇'
            out.append((pats, cube, self.term()))
            if self.peek()[1] == '|':
                self.next()
                continue
            break
        return out


def skip_until(parser, closers):
    depth = 0
    while True:
        tok = parser.peek()
        if tok[0] == 'eof':
            raise Parse('unfinished type')
        if depth == 0 and tok[1] in closers:
            return
        parser.next()
        if tok[1] in '([{':
            depth += 1
        elif tok[1] in ')]}':
            depth -= 1


def parse_def(toks):
    p = Parser(toks)
    p.next()
    name = p.next()[1]
    params = []
    while p.peek()[1] == '(':
        p.next()
        names = []
        while p.peek()[1] not in (':', ')'):
            names.append(p.next()[1])
        if p.peek()[1] == ':':
            p.next()
            skip_until(p, {')'})
        p.expect(')')
        params.extend(names)
    if p.peek()[1] == ':':
        p.next()
        skip_until(p, {'≔'})
    p.expect('≔')
    body = p.term()
    if p.peek()[0] != 'eof':
        tok = p.peek()
        raise Parse(f'unexpected {tok[1]} at line {tok[2]}')
    while body[0] == 'lam' and not body[2]:
        params = params + body[1]
        body = body[3]
    return name, params, body


# Origins: ('param', i, 0) is parameter i; ('sub', i, d) lies d >= 1
# constructors below parameter i; None is unrelated.

def origin_of(atom, env):
    if atom[0] == 'id' and atom[1] in env:
        return env[atom[1]]
    if atom[0] == 'paren' and len(atom[1]) == 1:
        inner = atom[1][0]
        if inner[0] == 'app' and len(inner[1]) == 1:
            return origin_of(inner[1][0], env)
        # suc. v, where v lies at least one constructor below a parameter
        if (inner[0] == 'app' and len(inner[1]) == 2 and inner[1][0][:2] == ('id', 'suc.')
                and inner[1][1][0] == 'id' and inner[1][1][1] in env):
            o = env[inner[1][1][1]]
            if o is not None and o[0] == 'sub':
                return ('sub', o[1], o[2] - 1) if o[2] >= 2 else ('param', o[1], 0)
    return None


def pattern_vars(pat):
    """The variables of a pattern, each with the number of constructors
    applied around it. Parentheses only group."""
    pos = 0

    def peek():
        if pos >= len(pat):
            raise Parse('unfinished pattern')
        return pat[pos]

    def is_ctor(tok):
        return tok[0] == 'num' or (tok[0] == 'id' and tok[1].endswith('.'))

    def atom(depth):
        nonlocal pos
        tok = peek()
        pos += 1
        if tok[1] == '(':
            out = whole(depth)
            if peek()[1] != ')':
                raise Parse(f'unbalanced pattern at line {tok[2]}')
            pos += 1
            return out
        if is_ctor(tok) or tok[1] == '_':
            return []
        if tok[0] == 'id':
            return [(tok[1], depth)]
        raise Parse(f'unexpected {tok[1]} in a pattern at line {tok[2]}')

    def whole(depth):
        nonlocal pos
        if is_ctor(peek()) and peek()[0] == 'id':
            pos += 1
            out = []
            while pos < len(pat) and pat[pos][1] != ')':
                out += atom(depth + 1)
            return out
        return atom(depth)

    out = whole(0)
    if pos != len(pat):
        raise Parse(f'unexpected {pat[pos][1]} in a pattern at line {pat[pos][2]}')
    return out


def bind_pattern(pat, cube, origin, env):
    for name, depth in pattern_vars(pat):
        if cube:
            # a cube of variables: v.0 and v.1 are the ends, v.2 the
            # identification, a constructor argument of the discriminee
            for suffix in ('0', '1', '2'):
                env[f'{name}.{suffix}'] = None
            if origin is not None and depth >= 1:
                env[f'{name}.2'] = ('sub', origin[1], origin[2] + depth)
        elif origin is None:
            env[name] = None
        elif depth >= 1:
            env[name] = ('sub', origin[1], origin[2] + depth)
        else:
            env[name] = origin


def visit(node, env, pos, ctx):
    kind = node[0]
    if kind == 'lam':
        inner = dict(env)
        for b in node[1]:
            inner[b] = None
            for suffix in ('0', '1', '2'):
                inner[f'{b}.{suffix}'] = None
        visit(node[3], inner, pos if pos in ('head', 'guard') else 'nested', ctx)
    elif kind == 'let':
        visit(node[2], env, 'nested', ctx)
        inner = dict(env)
        value = node[2]
        inner[node[1]] = (origin_of(value[1][0], env)
                          if value[0] == 'app' and len(value[1]) == 1 else None)
        visit(node[3], inner, pos, ctx)
    elif kind == 'match':
        for d in node[1]:
            visit(d, env, 'nested', ctx)
        origins = [origin_of(d[1][0], env) if d[0] == 'app' and len(d[1]) == 1 else None
                   for d in node[1]]
        for pats, cube, body in node[2]:
            inner = dict(env)
            for k, pat in enumerate(pats):
                bind_pattern(pat, cube, origins[k] if k < len(origins) else None, inner)
            visit(body, inner, pos, ctx)
    elif kind == 'comatch':
        inner_pos = 'guard' if pos in ('head', 'guard') else 'nested'
        for _, body in node[1]:
            visit(body, env, inner_pos, ctx)
    elif kind == 'mlam':
        for pats, cube, body in node[1]:
            inner = dict(env)
            for pat in pats:
                bind_pattern(pat, cube, None, inner)
            visit(body, inner, 'nested', ctx)
    elif kind == 'app':
        atoms = node[1]
        head = atoms[0]
        rest = atoms
        if head[0] == 'id' and head[1] in ctx['names'] and head[1] not in env:
            args = []
            for a in atoms[1:]:
                if a[0] == 'proj':
                    break
                args.append(a)
            projected = len(args) + 1 < len(atoms)
            ctx['calls'].append(dict(
                caller=ctx['me'], callee=head[1], line=head[2], nargs=len(args),
                origins=[origin_of(a, env) for a in args],
                pos='nested' if projected else pos))
            rest = atoms[1:]
        elif len(atoms) == 1:
            if head[0] == 'paren' and len(head[1]) == 1 and head[1][0][0] != 'ascr':
                visit(head[1][0], env, pos, ctx)
                return
            if head[0] in ('comatch', 'mlam'):
                visit(head, env, pos, ctx)
                return
        for a in rest:
            if a[0] == 'id':
                if a[1] in ctx['names'] and a[1] not in env and a is not head:
                    ctx['values'].append((ctx['me'], a[1], a[2]))
            elif a[0] == 'paren':
                for item in a[1]:
                    if item[0] == 'ascr':
                        visit(item[1], env, 'nested', ctx)
                        visit(item[2], env, 'nested', ctx)
                    else:
                        visit(item, env, 'nested', ctx)
            elif a[0] in ('comatch', 'mlam'):
                visit(a, env, 'nested', ctx)
    elif kind == 'seq':
        for item in node[1]:
            visit(item, env, 'nested', ctx)


def compose(g1, g2):
    out = {}
    for (i, j, s1) in g1:
        for (j2, k, s2) in g2:
            if j == j2:
                out[(i, k)] = out.get((i, k), False) or s1 or s2
    return frozenset((i, k, s) for (i, k), s in out.items())


def size_change(calls, arity):
    """Return the cycles on which no parameter decreases."""
    edges = set()
    for c in calls:
        graph = {}
        for j, o in enumerate(c['origins'][:arity[c['callee']]]):
            if o is not None:
                graph[(o[1], j)] = graph.get((o[1], j), False) or o[0] == 'sub'
        edges.add((c['caller'], c['callee'],
                   frozenset((i, j, s) for (i, j), s in graph.items())))
    closure = set(edges)
    while True:
        new = {(f, h, compose(g1, g2))
               for (f, g, g1) in closure for (g_, h, g2) in edges if g_ == g}
        new -= closure
        if not new:
            break
        closure |= new
    return sorted({f for (f, g, gr) in closure
                   if f == g and compose(gr, gr) == gr
                   and not any(i == j and s for (i, j, s) in gr)})


def split(path):
    text = open(path, encoding='utf-8').read()
    text = re.sub(r'\{`.*?`\}', lambda m: '\n' * m.group(0).count('\n'), text, flags=re.S)
    chunks, cur = [], None
    for n, line in enumerate(text.split('\n'), 1):
        m = re.match(r'^(def|and|import|notation|axiom|section|end|option)\b', line)
        if m:
            if cur:
                chunks.append(cur)
            cur = [m.group(1), n, [line]]
        elif cur is not None:
            cur[2].append(line)
    if cur:
        chunks.append(cur)
    groups = []
    for kind, n, lines in chunks:
        if kind == 'def':
            groups.append([])
        if kind in ('def', 'and') and groups:
            groups[-1].append((n, '\n'.join(lines)))
    return groups


def body_text(text):
    depth = 0
    for i, ch in enumerate(text):
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        elif ch == '≔' and depth == 0:
            return text[i + 1:]
    return ''


def audit_group(path, group):
    parsed, failed, names = [], [], []
    for n, text in group:
        names.append(re.match(r'(?:def|and)\s+(\S+)', text).group(1))
        try:
            parsed.append((n,) + parse_def(tokens(text, n)))
        except Parse as e:
            failed.append((n, names[-1], str(e)))
    mention = re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(map(re.escape, names))
                         + r")(?![A-Za-z0-9_'])")
    mentions = sum(len(mention.findall(body_text(t))) for _, t in group)
    if mentions == 0:
        return None
    if re.match(r'\s*(data|codata)\s*\[', body_text(group[0][1])):
        return None
    label = ', '.join(names)
    where = f'{path}:{group[0][0]}'
    if failed:
        return dict(where=where, label=label, ok=False,
                    why=f'could not parse {failed[0][1]} ({failed[0][2]})')
    ctx = dict(names=set(names), calls=[], values=[])
    try:
        for n, name, params, body in parsed:
            ctx['me'] = name
            visit(body, {p: ('param', i, 0) for i, p in enumerate(params) if p != '_'},
                  'head', ctx)
    except Parse as e:
        return dict(where=where, label=label, ok=False, why=f'could not parse {name} ({e})')
    calls = ctx['calls']
    arity = {name: len(params) for _, name, params, _ in parsed}
    problems = []
    if len(calls) + len(ctx['values']) != mentions:
        problems.append(f'found {len(calls)} calls for {mentions} mentions')
    for me, callee, line in ctx['values']:
        problems.append(f'{me} uses {callee} as a value at line {line}')
    for c in calls:
        if c['nargs'] < arity[c['callee']]:
            problems.append(f"{c['caller']} applies {c['callee']} partially at line {c['line']}")
    corecursive = any(c['pos'] == 'guard' for c in calls)
    if corecursive:
        for c in calls:
            if c['pos'] == 'nested':
                problems.append(f"{c['caller']} calls {c['callee']} under a function at line {c['line']}")
        stuck = size_change([c for c in calls if c['pos'] == 'head'], arity)
    else:
        stuck = size_change(calls, arity)
    for f in stuck:
        problems.append(f'no parameter decreases on a cycle through {f}')
    if problems:
        return dict(where=where, label=label, ok=False, why='; '.join(problems))
    if corecursive:
        heads = sorted({(c['caller'], c['callee']) for c in calls if c['pos'] == 'head'})
        why = 'corecursive: every call is the whole value of a field'
        if heads:
            why = ('corecursive: the calls ' + ', '.join(f'{a} → {b}' for a, b in heads)
                   + ' are unguarded, and every cycle passes through a field')
        kind = 'corecursive'
    elif len(parsed) == 1:
        name, params = parsed[0][1], parsed[0][2]
        common = None
        for c in calls:
            here = {j for j, o in enumerate(c['origins']) if o and o[0] == 'sub' and o[1] == j}
            common = here if common is None else common & here
        if common:
            why = 'structural on ' + ' and '.join(params[j] for j in sorted(common))
            kind = 'structural'
        else:
            why = 'size-change: every cycle makes some parameter smaller'
            kind = 'size-change'
    else:
        reach = {(c['caller'], c['callee']) for c in calls}
        while True:
            more = {(a, d) for (a, b) in reach for (c, d) in reach if b == c} - reach
            if not more:
                break
            reach |= more
        cyclic = any(a == b for (a, b) in reach)
        why = ('mutual: every cycle of calls makes some parameter smaller' if cyclic
               else 'no cycle between the members')
        kind = 'mutual' if cyclic else 'acyclic'
    return dict(where=where, label=label, ok=True, why=why, kind=kind)


def top_split(text, sep):
    """Split text at the occurrences of sep outside brackets."""
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        elif ch == sep and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return parts


def declared_types(decl, kind):
    """The types in the body of a data or codata declaration: of each
    argument of each constructor and of the type it returns, or of each
    field."""
    out = []
    for clause in top_split(decl, '|'):
        if kind == 'data':
            depth, start = 0, None
            for i, ch in enumerate(clause):
                if ch in '([{':
                    if depth == 0 and ch == '(':
                        start = i
                    depth += 1
                elif ch in ')]}':
                    depth -= 1
                    if depth == 0 and ch == ')' and start is not None:
                        parts = top_split(clause[start + 1:i], ':')
                        if len(parts) > 1:
                            out.append(':'.join(parts[1:]).strip())
                        start = None
        parts = top_split(clause, ':')
        if len(parts) > 1:
            out.append(':'.join(parts[1:]).strip())
    return out


def whole_type(name, ty):
    """Whether ty is name applied to arguments that do not mention it."""
    m = re.match(re.escape(name) + r"(?![A-Za-z0-9_'])", ty)
    if not m or occurrences(name, ty[m.end():]):
        return False
    # the arguments: names, numerals and parenthesised terms
    rest = ty[m.end():]
    while True:
        flat = re.sub(r'\([^()]*\)', ' x ', rest)
        if flat == rest:
            break
        rest = flat
    return re.fullmatch(r"(?:\s+(?:[A-Za-z_][A-Za-z0-9_']*\.?|[0-9]+))*\s*", rest) is not None


def occurrences(name, text):
    return len(re.findall(r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'])",
                          text))


def datatypes(path):
    """Each datatype, with the types in its declaration that mention it
    other than as the whole type, and the definitions made with it."""
    out = []
    for group in split(path):
        names = [re.match(r'(?:def|and)\s+(\S+)', text).group(1) for _, text in group]
        for n, text in group:
            m = re.match(r'(?:def|and)\s+(\S+)[^≔]*≔\s*(data|codata)\s*\[', text)
            if not m:
                continue
            name, kind = m.group(1), m.group(2)
            depth, i = 1, m.end()
            while depth and i < len(text):
                depth += {'[': 1, ']': -1}.get(text[i], 0)
                i += 1
            decl = ' '.join(text[m.end():i - 1].split())
            types = declared_types(decl, kind)
            other = [t for t in types if occurrences(name, t) and not whole_type(name, t)]
            if occurrences(name, decl) != sum(occurrences(name, t) for t in types):
                other.append('an occurrence outside the types the script reads')
            out.append(dict(where=f'{path}:{n}', name=name, kind=kind, other=other,
                            together=[x for x in names if x != name],
                            recursive=occurrences(name, decl) > 0))
    return out


def type_problem(t):
    why = []
    if t['other']:
        why.append('occurs in its own constructors other than as the whole type: '
                   + '; '.join(t['other']))
    if t['together']:
        why.append('defined together with ' + ', '.join(t['together'])
                   + ', through which it could occur in its own constructors')
    return '; '.join(why)


def type_reason(t):
    return type_problem(t) or (
        'occurs in its own constructors only as the whole type of an argument, result or field'
        if t['recursive'] else 'does not occur in its own constructors')


def self_test(show):
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'recursion-audit-tests')
    failures, total = [], 0
    for name, want in (('flagged.ny', False), ('accepted.ny', True)):
        path = os.path.join(here, name)
        types = {t['name']: t for t in datatypes(path)}
        tests = 0
        for group in split(path):
            members = [re.match(r'(?:def|and)\s+(\S+)', text).group(1) for _, text in group]
            label = ', '.join(members)
            r = audit_group(path, group)
            ts = [types[m] for m in members if m in types]
            problems = [type_problem(t) for t in ts]
            if r is None and not ts:
                failures.append(f'{name}: {label} is neither recursive nor a datatype')
                continue
            tests += 1
            if r is not None and r['why'].startswith('could not parse'):
                failures.append(f"{name}: {label}: {r['why']}")
            reasons = [r['why']] if r is not None else []
            reasons += [f"{t['name']} {type_reason(t)}" for t in ts]
            ok = (r is None or r['ok']) and not any(problems)
            if show:
                print(f"{name}:{group[0][0]}  {label}: {'accepted' if ok else 'printed'}: "
                      + '; '.join(reasons))
            if ok != want:
                failures.append(f"{name}: {label} was {'accepted' if ok else 'printed'}: "
                                + '; '.join(reasons))
        print(f"{name}: {tests} tests, each to be {'accepted' if want else 'printed'}")
        total += tests
    for f in failures:
        print('FAIL ' + f)
    print(f'{len(failures)} of {total} tests failed' if failures else f'all {total} tests pass')
    return 1 if failures else 0


def main(argv):
    show = '--list' in argv
    if '--test' in argv:
        return self_test(show)
    files = [a for a in argv if a not in ('--list', '--test')]
    if not files:
        root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
        os.chdir(root)
        files = sorted(glob.glob('lib/*.ny')) + sorted(glob.glob('topics/*/*.ny'))
    results, types = [], []
    for path in files:
        for group in split(path):
            r = audit_group(path, group)
            if r:
                results.append(r)
        types.extend(datatypes(path))
    accepted = [r for r in results if r['ok']]
    counts = {}
    for r in accepted:
        counts[r['kind']] = counts.get(r['kind'], 0) + 1
    if show:
        for r in accepted:
            print(f"{r['where']}  {r['label']}: {r['why']}")
        print()
    print(f'{len(results)} recursive groups in {len(files)} files; {len(accepted)} accepted: '
          + ', '.join(f'{n} {k}' for k, n in sorted(counts.items())))
    for r in accepted:
        if r['kind'] in ('mutual', 'corecursive', 'size-change'):
            print(f"  {r['where']}  {r['label']}: {r['why']}")
    rest = [r for r in results if not r['ok']]
    print(f'{len(rest)} to read by hand:')
    for r in rest:
        print(f"  {r['where']}  {r['label']}: {r['why']}")
    if show:
        print()
        for t in types:
            if not type_problem(t):
                print(f"{t['where']}  {t['name']} ({t['kind']}): {type_reason(t)}")
    odd = [t for t in types if type_problem(t)]
    print(f'{len(types)} datatypes; {len(odd)} to read by hand' + (':' if odd else ''))
    for t in odd:
        print(f"  {t['where']}  {t['name']}: {type_reason(t)}")
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
