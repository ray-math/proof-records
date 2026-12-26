import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range183Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range183Bad : List (Nat × Nat) := []

def erdos1011PriceS8L7Range183Table : List Erdos1011PriceWitness :=
  [
  ⟨183, 1, 4, 2, 28⟩,
  ⟨183, 2, 4, 4, 28⟩,
  ⟨183, 4, 4, 2, 28⟩,
  ⟨183, 5, 4, 4, 44⟩,
  ⟨183, 16, 4, 2, 28⟩,
  ⟨183, 17, 4, 4, 44⟩,
  ⟨183, 18, 3, 5, 44⟩,
  ⟨183, 20, 4, 4, 46⟩,
  ⟨183, 21, 4, 4, 56⟩,
  ⟨183, 32, 4, 2, 28⟩,
  ⟨183, 33, 4, 4, 46⟩,
  ⟨183, 34, 3, 5, 44⟩,
  ⟨183, 36, 4, 4, 44⟩,
  ⟨183, 37, 4, 4, 56⟩,
  ⟨183, 128, 4, 4, 28⟩,
  ⟨183, 129, 3, 5, 44⟩,
  ⟨183, 130, 2, 6, 42⟩,
  ⟨183, 132, 3, 5, 44⟩,
  ⟨183, 133, 2, 6, 52⟩,
  ⟨183, 144, 3, 5, 44⟩,
  ⟨183, 145, 2, 6, 50⟩,
  ⟨183, 146, 2, 6, 48⟩,
  ⟨183, 148, 2, 6, 54⟩,
  ⟨183, 149, 2, 6, 56⟩,
  ⟨183, 160, 3, 5, 44⟩,
  ⟨183, 161, 2, 6, 54⟩,
  ⟨183, 162, 2, 6, 48⟩,
  ⟨183, 164, 2, 6, 50⟩,
  ⟨183, 165, 2, 6, 56⟩,
  ⟨184, 8, 6, 4, 24⟩,
  ⟨184, 16, 6, 6, 24⟩,
  ⟨184, 32, 6, 4, 24⟩,
  ⟨184, 40, 6, 6, 36⟩,
  ⟨184, 128, 6, 6, 24⟩,
  ⟨184, 136, 4, 6, 38⟩,
  ⟨184, 144, 4, 8, 36⟩,
  ⟨184, 160, 4, 6, 38⟩,
  ⟨184, 168, 4, 8, 42⟩,
  ⟨185, 1, 6, 2, 28⟩,
  ⟨185, 8, 4, 4, 30⟩,
  ⟨185, 9, 4, 4, 42⟩,
  ⟨185, 16, 4, 6, 28⟩,
  ⟨185, 17, 4, 6, 42⟩,
  ⟨185, 32, 6, 4, 28⟩,
  ⟨185, 33, 4, 4, 44⟩,
  ⟨185, 40, 4, 4, 44⟩,
  ⟨185, 41, 4, 6, 50⟩,
  ⟨185, 128, 4, 6, 28⟩,
  ⟨185, 129, 4, 6, 42⟩,
  ⟨185, 136, 4, 6, 42⟩,
  ⟨185, 137, 4, 6, 48⟩,
  ⟨185, 144, 3, 6, 42⟩,
  ⟨185, 145, 3, 6, 49⟩,
  ⟨185, 160, 4, 6, 42⟩,
  ⟨185, 161, 4, 6, 50⟩,
  ⟨185, 168, 3, 6, 50⟩,
  ⟨185, 169, 4, 6, 52⟩,
  ⟨186, 2, 6, 2, 28⟩,
  ⟨186, 8, 6, 4, 28⟩,
  ⟨186, 10, 4, 4, 44⟩,
  ⟨186, 16, 4, 6, 28⟩,
  ⟨186, 18, 4, 6, 42⟩,
  ⟨186, 32, 4, 4, 30⟩,
  ⟨186, 34, 4, 4, 42⟩,
  ⟨186, 40, 4, 4, 44⟩,
  ⟨186, 42, 4, 6, 50⟩,
  ⟨186, 128, 4, 6, 28⟩,
  ⟨186, 130, 4, 6, 42⟩,
  ⟨186, 136, 4, 6, 42⟩,
  ⟨186, 138, 4, 6, 50⟩,
  ⟨186, 144, 3, 6, 42⟩,
  ⟨186, 146, 3, 6, 49⟩,
  ⟨186, 160, 4, 6, 42⟩,
  ⟨186, 162, 4, 6, 48⟩,
  ⟨186, 168, 3, 6, 50⟩,
  ⟨186, 170, 4, 6, 52⟩]

theorem erdos1011PriceS8L7Range183Keys :
    erdos1011PriceS8L7Range183Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 183 4 := by
  decide +kernel

theorem erdos1011PriceS8L7Range183Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range183Limit erdos1011PriceS8L7Range183Bad erdos1011PriceS8L7Range183Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range183Witness {R J : Nat}
    (hR : 183 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range183Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range183Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range183Keys
    erdos1011PriceS8L7Range183Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range183Witness
