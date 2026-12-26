import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range52Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range52Bad : List (Nat × Nat) := [(55, 21), (55, 37), (59, 41), (59, 42)]

def erdos1011PriceS8L7Range52Table : List Erdos1011PriceWitness :=
  [
  ⟨52, 4, 8, 6, 22⟩,
  ⟨52, 16, 6, 6, 24⟩,
  ⟨52, 20, 6, 8, 32⟩,
  ⟨52, 32, 6, 8, 22⟩,
  ⟨52, 36, 6, 8, 30⟩,
  ⟨53, 1, 6, 4, 28⟩,
  ⟨53, 4, 6, 4, 28⟩,
  ⟨53, 5, 6, 6, 40⟩,
  ⟨53, 16, 6, 6, 28⟩,
  ⟨53, 17, 6, 6, 40⟩,
  ⟨53, 20, 6, 6, 42⟩,
  ⟨53, 21, 6, 6, 44⟩,
  ⟨53, 32, 6, 6, 28⟩,
  ⟨53, 33, 6, 6, 42⟩,
  ⟨53, 36, 6, 6, 40⟩,
  ⟨53, 37, 6, 6, 44⟩,
  ⟨54, 2, 6, 6, 28⟩,
  ⟨54, 4, 6, 6, 28⟩,
  ⟨54, 16, 6, 6, 28⟩,
  ⟨54, 18, 6, 6, 42⟩,
  ⟨54, 20, 6, 6, 44⟩,
  ⟨54, 32, 6, 6, 28⟩,
  ⟨54, 34, 4, 8, 40⟩,
  ⟨54, 36, 6, 6, 42⟩,
  ⟨55, 1, 6, 4, 32⟩,
  ⟨55, 2, 4, 6, 32⟩,
  ⟨55, 4, 6, 4, 32⟩,
  ⟨55, 5, 4, 6, 50⟩,
  ⟨55, 16, 6, 4, 32⟩,
  ⟨55, 17, 4, 6, 50⟩,
  ⟨55, 18, 4, 6, 46⟩,
  ⟨55, 20, 4, 6, 52⟩,
  ⟨55, 21, 4, 6, 58⟩,
  ⟨55, 32, 6, 4, 32⟩,
  ⟨55, 33, 4, 6, 52⟩,
  ⟨55, 34, 4, 6, 46⟩,
  ⟨55, 36, 4, 6, 50⟩,
  ⟨55, 37, 4, 6, 58⟩,
  ⟨56, 8, 8, 6, 24⟩,
  ⟨56, 16, 6, 8, 24⟩,
  ⟨56, 32, 8, 6, 24⟩,
  ⟨56, 40, 8, 8, 32⟩,
  ⟨57, 1, 6, 4, 30⟩,
  ⟨57, 8, 6, 6, 30⟩,
  ⟨57, 9, 6, 6, 42⟩,
  ⟨57, 16, 6, 8, 28⟩,
  ⟨57, 17, 6, 8, 42⟩,
  ⟨57, 32, 6, 6, 30⟩,
  ⟨57, 33, 6, 6, 44⟩,
  ⟨57, 40, 6, 6, 44⟩,
  ⟨57, 41, 6, 8, 46⟩,
  ⟨58, 2, 6, 4, 30⟩,
  ⟨58, 8, 6, 6, 30⟩,
  ⟨58, 10, 6, 6, 44⟩,
  ⟨58, 16, 6, 8, 28⟩,
  ⟨58, 18, 6, 8, 42⟩,
  ⟨58, 32, 6, 6, 30⟩,
  ⟨58, 34, 6, 6, 42⟩,
  ⟨58, 40, 6, 6, 44⟩,
  ⟨58, 42, 6, 8, 46⟩,
  ⟨59, 1, 6, 4, 32⟩,
  ⟨59, 2, 6, 4, 32⟩,
  ⟨59, 8, 6, 4, 32⟩,
  ⟨59, 9, 4, 6, 50⟩,
  ⟨59, 10, 4, 6, 52⟩,
  ⟨59, 16, 4, 6, 32⟩,
  ⟨59, 17, 4, 6, 46⟩,
  ⟨59, 18, 4, 6, 46⟩,
  ⟨59, 32, 6, 4, 32⟩,
  ⟨59, 33, 4, 6, 52⟩,
  ⟨59, 34, 4, 6, 50⟩,
  ⟨59, 40, 4, 6, 50⟩,
  ⟨59, 41, 4, 6, 58⟩,
  ⟨59, 42, 4, 6, 58⟩]

theorem erdos1011PriceS8L7Range52Keys :
    erdos1011PriceS8L7Range52Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 52 8 := by
  decide +kernel

theorem erdos1011PriceS8L7Range52Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range52Limit erdos1011PriceS8L7Range52Bad erdos1011PriceS8L7Range52Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range52Witness {R J : Nat}
    (hR : 52 ≤ R ∧ R < 60) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range52Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range52Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range52Keys
    erdos1011PriceS8L7Range52Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range52Witness
