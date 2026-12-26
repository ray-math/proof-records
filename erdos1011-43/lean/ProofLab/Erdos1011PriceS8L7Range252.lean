import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range252Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range252Bad : List (Nat × Nat) := [(252, 212), (253, 149), (253, 165), (253, 169), (253, 212)]

def erdos1011PriceS8L7Range252Table : List Erdos1011PriceWitness :=
  [
  ⟨252, 4, 4, 2, 24⟩,
  ⟨252, 8, 4, 4, 24⟩,
  ⟨252, 16, 4, 4, 24⟩,
  ⟨252, 20, 3, 4, 42⟩,
  ⟨252, 32, 4, 4, 24⟩,
  ⟨252, 36, 3, 4, 42⟩,
  ⟨252, 40, 3, 5, 42⟩,
  ⟨252, 64, 4, 2, 24⟩,
  ⟨252, 68, 3, 4, 40⟩,
  ⟨252, 72, 3, 4, 42⟩,
  ⟨252, 80, 3, 4, 42⟩,
  ⟨252, 84, 3, 5, 51⟩,
  ⟨252, 128, 4, 4, 24⟩,
  ⟨252, 132, 3, 5, 42⟩,
  ⟨252, 136, 3, 5, 42⟩,
  ⟨252, 144, 3, 5, 42⟩,
  ⟨252, 148, 3, 6, 52⟩,
  ⟨252, 160, 3, 5, 42⟩,
  ⟨252, 164, 2, 6, 52⟩,
  ⟨252, 168, 2, 6, 52⟩,
  ⟨252, 192, 3, 5, 42⟩,
  ⟨252, 196, 3, 5, 51⟩,
  ⟨252, 200, 2, 6, 52⟩,
  ⟨252, 208, 3, 6, 52⟩,
  ⟨252, 212, 2, 6, 58⟩,
  ⟨253, 1, 3, 1, 25⟩,
  ⟨253, 4, 3, 1, 25⟩,
  ⟨253, 5, 3, 3, 42⟩,
  ⟨253, 8, 3, 3, 26⟩,
  ⟨253, 9, 3, 3, 42⟩,
  ⟨253, 16, 3, 3, 26⟩,
  ⟨253, 17, 3, 3, 42⟩,
  ⟨253, 20, 3, 3, 42⟩,
  ⟨253, 21, 3, 4, 55⟩,
  ⟨253, 32, 3, 3, 26⟩,
  ⟨253, 33, 3, 3, 42⟩,
  ⟨253, 36, 3, 3, 42⟩,
  ⟨253, 37, 3, 4, 55⟩,
  ⟨253, 40, 3, 4, 44⟩,
  ⟨253, 41, 2, 6, 56⟩,
  ⟨253, 64, 3, 3, 26⟩,
  ⟨253, 68, 3, 3, 42⟩,
  ⟨253, 72, 2, 4, 42⟩,
  ⟨253, 80, 3, 4, 44⟩,
  ⟨253, 84, 2, 6, 56⟩,
  ⟨253, 128, 3, 3, 26⟩,
  ⟨253, 129, 2, 4, 42⟩,
  ⟨253, 132, 2, 4, 42⟩,
  ⟨253, 133, 2, 4, 56⟩,
  ⟨253, 136, 2, 6, 40⟩,
  ⟨253, 137, 2, 6, 50⟩,
  ⟨253, 144, 2, 4, 42⟩,
  ⟨253, 145, 2, 6, 52⟩,
  ⟨253, 148, 2, 6, 52⟩,
  ⟨253, 149, 2, 6, 60⟩,
  ⟨253, 160, 2, 4, 42⟩,
  ⟨253, 161, 2, 6, 52⟩,
  ⟨253, 164, 2, 6, 52⟩,
  ⟨253, 165, 2, 6, 60⟩,
  ⟨253, 168, 2, 6, 50⟩,
  ⟨253, 169, 2, 6, 58⟩,
  ⟨253, 192, 2, 6, 40⟩,
  ⟨253, 196, 2, 6, 50⟩,
  ⟨253, 200, 2, 6, 48⟩,
  ⟨253, 208, 2, 6, 50⟩,
  ⟨253, 212, 2, 6, 58⟩]

theorem erdos1011PriceS8L7Range252Keys :
    erdos1011PriceS8L7Range252Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 252 2 := by
  decide +kernel

theorem erdos1011PriceS8L7Range252Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range252Limit erdos1011PriceS8L7Range252Bad erdos1011PriceS8L7Range252Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range252Witness {R J : Nat}
    (hR : 252 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range252Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range252Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range252Keys
    erdos1011PriceS8L7Range252Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range252Witness
