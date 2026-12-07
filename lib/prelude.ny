{` Basic types. Equality is Narya's identity type Id, used through the
utilities in id.ny. `}

def Empty : Type ≔ data []

def absurd (A : Type) (e : Empty) : A ≔ match e [ ]

def Not (A : Type) : Type ≔ A → Empty

def Unit : Type ≔ sig ()

def Bool : Type ≔ data [ false. | true. ]

{` The dependent pair, and the pair of two independent types. `}
def Pair (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def Prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def Sum (A B : Type) : Type ≔ data [ inl. (_ : A) | inr. (_ : B) ]

def Option (A : Type) : Type ≔ data [ none. | some. (_ : A) ]

def List (A : Type) : Type ≔ data [ nil. | cons. (x : A) (xs : List A) ]
