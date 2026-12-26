import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range221Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range221Bad : List (Nat × Nat) := [(222, 74), (222, 84), (222, 202), (222, 210), (222, 212)]

def erdos1011PriceS8L7Range221Table : List Erdos1011PriceWitness :=
  [
  ⟨221, 1, 4, 2, 28⟩,
  ⟨221, 4, 4, 2, 28⟩,
  ⟨221, 5, 4, 4, 46⟩,
  ⟨221, 8, 4, 4, 28⟩,
  ⟨221, 9, 3, 5, 44⟩,
  ⟨221, 16, 4, 2, 28⟩,
  ⟨221, 17, 4, 4, 44⟩,
  ⟨221, 20, 4, 4, 44⟩,
  ⟨221, 21, 4, 4, 56⟩,
  ⟨221, 64, 4, 2, 28⟩,
  ⟨221, 68, 4, 4, 44⟩,
  ⟨221, 72, 3, 5, 44⟩,
  ⟨221, 80, 4, 4, 46⟩,
  ⟨221, 84, 4, 4, 56⟩,
  ⟨221, 128, 4, 4, 28⟩,
  ⟨221, 129, 3, 5, 44⟩,
  ⟨221, 132, 3, 5, 44⟩,
  ⟨221, 133, 2, 6, 54⟩,
  ⟨221, 136, 2, 6, 42⟩,
  ⟨221, 137, 2, 6, 48⟩,
  ⟨221, 144, 3, 5, 44⟩,
  ⟨221, 145, 2, 6, 50⟩,
  ⟨221, 148, 2, 6, 52⟩,
  ⟨221, 149, 2, 6, 56⟩,
  ⟨221, 192, 3, 5, 44⟩,
  ⟨221, 196, 2, 6, 50⟩,
  ⟨221, 200, 2, 6, 48⟩,
  ⟨221, 208, 2, 6, 54⟩,
  ⟨221, 212, 2, 6, 56⟩,
  ⟨222, 2, 4, 2, 30⟩,
  ⟨222, 4, 4, 4, 30⟩,
  ⟨222, 8, 4, 4, 30⟩,
  ⟨222, 10, 4, 4, 48⟩,
  ⟨222, 16, 4, 2, 30⟩,
  ⟨222, 18, 4, 4, 46⟩,
  ⟨222, 20, 4, 4, 48⟩,
  ⟨222, 64, 4, 0, 28⟩,
  ⟨222, 66, 4, 2, 46⟩,
  ⟨222, 68, 4, 4, 46⟩,
  ⟨222, 72, 4, 4, 46⟩,
  ⟨222, 74, 3, 5, 58⟩,
  ⟨222, 80, 4, 2, 46⟩,
  ⟨222, 82, 4, 4, 56⟩,
  ⟨222, 84, 3, 5, 58⟩,
  ⟨222, 128, 4, 4, 30⟩,
  ⟨222, 130, 3, 5, 47⟩,
  ⟨222, 132, 2, 6, 44⟩,
  ⟨222, 136, 2, 6, 44⟩,
  ⟨222, 138, 2, 6, 52⟩,
  ⟨222, 144, 3, 5, 47⟩,
  ⟨222, 146, 2, 6, 52⟩,
  ⟨222, 148, 2, 6, 52⟩,
  ⟨222, 192, 4, 4, 46⟩,
  ⟨222, 194, 2, 6, 56⟩,
  ⟨222, 196, 2, 6, 52⟩,
  ⟨222, 200, 2, 6, 52⟩,
  ⟨222, 202, 2, 6, 58⟩,
  ⟨222, 208, 2, 6, 56⟩,
  ⟨222, 210, 2, 6, 58⟩,
  ⟨222, 212, 2, 6, 58⟩]

theorem erdos1011PriceS8L7Range221Keys :
    erdos1011PriceS8L7Range221Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 221 2 := by
  decide +kernel

theorem erdos1011PriceS8L7Range221Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range221Limit erdos1011PriceS8L7Range221Bad erdos1011PriceS8L7Range221Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range221Witness {R J : Nat}
    (hR : 221 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range221Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range221Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range221Keys
    erdos1011PriceS8L7Range221Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range221Witness
