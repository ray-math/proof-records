import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range47Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range47Bad : List (Nat × Nat) := [(47, 37), (47, 41), (47, 42)]

def erdos1011PriceS8L7Range47Table : List Erdos1011PriceWitness :=
  [
  ⟨47, 1, 6, 4, 34⟩,
  ⟨47, 2, 6, 6, 34⟩,
  ⟨47, 4, 6, 6, 34⟩,
  ⟨47, 5, 4, 6, 52⟩,
  ⟨47, 8, 6, 4, 34⟩,
  ⟨47, 9, 6, 6, 52⟩,
  ⟨47, 10, 4, 6, 52⟩,
  ⟨47, 32, 6, 2, 32⟩,
  ⟨47, 33, 6, 4, 52⟩,
  ⟨47, 34, 4, 6, 52⟩,
  ⟨47, 36, 4, 6, 52⟩,
  ⟨47, 37, 4, 6, 60⟩,
  ⟨47, 40, 6, 4, 52⟩,
  ⟨47, 41, 6, 6, 60⟩,
  ⟨47, 42, 4, 6, 60⟩,
  ⟨48, 16, 8, 8, 16⟩,
  ⟨48, 32, 8, 8, 16⟩,
  ⟨49, 1, 8, 6, 22⟩,
  ⟨49, 16, 6, 8, 22⟩,
  ⟨49, 17, 6, 8, 30⟩,
  ⟨49, 32, 6, 6, 24⟩,
  ⟨49, 33, 6, 8, 32⟩,
  ⟨50, 2, 8, 6, 24⟩,
  ⟨50, 16, 8, 8, 24⟩,
  ⟨50, 18, 6, 8, 32⟩,
  ⟨50, 32, 8, 8, 24⟩,
  ⟨50, 34, 6, 8, 32⟩,
  ⟨51, 1, 6, 6, 28⟩,
  ⟨51, 2, 6, 6, 28⟩,
  ⟨51, 16, 6, 6, 28⟩,
  ⟨51, 17, 6, 6, 42⟩,
  ⟨51, 18, 4, 8, 40⟩,
  ⟨51, 32, 6, 6, 28⟩,
  ⟨51, 33, 6, 6, 44⟩,
  ⟨51, 34, 6, 6, 42⟩]

theorem erdos1011PriceS8L7Range47Keys :
    erdos1011PriceS8L7Range47Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 47 5 := by
  decide +kernel

theorem erdos1011PriceS8L7Range47Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range47Limit erdos1011PriceS8L7Range47Bad erdos1011PriceS8L7Range47Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range47Witness {R J : Nat}
    (hR : 47 ≤ R ∧ R < 52) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range47Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range47Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range47Keys
    erdos1011PriceS8L7Range47Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range47Witness
