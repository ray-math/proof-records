import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range32Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range32Bad : List (Nat × Nat) := []

def erdos1011PriceS8L7Range32Table : List Erdos1011PriceWitness :=
  [
  ⟨32, 32, 0, 8, 8⟩,
  ⟨33, 1, 6, 6, 16⟩,
  ⟨33, 32, 6, 6, 16⟩,
  ⟨33, 33, 0, 8, 16⟩,
  ⟨34, 2, 8, 8, 16⟩,
  ⟨34, 32, 8, 8, 16⟩,
  ⟨34, 34, 0, 8, 16⟩,
  ⟨35, 1, 6, 6, 24⟩,
  ⟨35, 2, 6, 8, 22⟩,
  ⟨35, 32, 8, 6, 22⟩,
  ⟨35, 33, 6, 8, 32⟩,
  ⟨35, 34, 6, 8, 30⟩,
  ⟨36, 4, 8, 8, 16⟩,
  ⟨36, 32, 8, 8, 16⟩,
  ⟨36, 36, 0, 8, 16⟩,
  ⟨37, 1, 6, 6, 22⟩,
  ⟨37, 4, 6, 6, 22⟩,
  ⟨37, 5, 6, 6, 30⟩,
  ⟨37, 32, 6, 6, 22⟩,
  ⟨37, 33, 6, 6, 30⟩,
  ⟨37, 36, 4, 6, 28⟩,
  ⟨37, 37, 0, 8, 24⟩,
  ⟨38, 2, 8, 8, 24⟩,
  ⟨38, 4, 8, 8, 24⟩,
  ⟨38, 32, 8, 6, 24⟩,
  ⟨38, 34, 6, 8, 32⟩,
  ⟨38, 36, 6, 8, 32⟩,
  ⟨39, 1, 6, 6, 30⟩,
  ⟨39, 2, 6, 8, 28⟩,
  ⟨39, 4, 6, 6, 30⟩,
  ⟨39, 5, 6, 6, 44⟩,
  ⟨39, 32, 6, 4, 30⟩,
  ⟨39, 33, 6, 6, 44⟩,
  ⟨39, 34, 6, 8, 42⟩,
  ⟨39, 36, 6, 6, 42⟩,
  ⟨39, 37, 6, 8, 46⟩,
  ⟨40, 8, 6, 6, 16⟩,
  ⟨40, 32, 6, 6, 16⟩,
  ⟨40, 40, 0, 8, 16⟩,
  ⟨41, 1, 6, 6, 22⟩,
  ⟨41, 8, 6, 6, 22⟩,
  ⟨41, 9, 4, 6, 28⟩,
  ⟨41, 32, 6, 6, 22⟩,
  ⟨41, 33, 6, 6, 30⟩,
  ⟨41, 40, 6, 6, 30⟩,
  ⟨41, 41, 0, 8, 24⟩,
  ⟨42, 2, 6, 6, 22⟩,
  ⟨42, 8, 6, 6, 22⟩,
  ⟨42, 10, 6, 6, 30⟩,
  ⟨42, 32, 6, 6, 22⟩,
  ⟨42, 34, 4, 6, 28⟩,
  ⟨42, 40, 6, 6, 30⟩,
  ⟨42, 42, 0, 8, 24⟩,
  ⟨43, 1, 6, 6, 28⟩,
  ⟨43, 2, 6, 6, 28⟩,
  ⟨43, 8, 6, 4, 28⟩,
  ⟨43, 9, 6, 6, 40⟩,
  ⟨43, 10, 6, 6, 42⟩,
  ⟨43, 32, 6, 4, 28⟩,
  ⟨43, 33, 6, 6, 42⟩,
  ⟨43, 34, 6, 6, 40⟩,
  ⟨43, 40, 6, 6, 40⟩,
  ⟨43, 41, 6, 6, 44⟩,
  ⟨43, 42, 6, 6, 44⟩,
  ⟨44, 4, 6, 8, 22⟩,
  ⟨44, 8, 6, 6, 24⟩,
  ⟨44, 32, 8, 6, 22⟩,
  ⟨44, 36, 6, 8, 30⟩,
  ⟨44, 40, 6, 8, 32⟩,
  ⟨45, 1, 6, 4, 28⟩,
  ⟨45, 4, 6, 6, 28⟩,
  ⟨45, 5, 6, 6, 42⟩,
  ⟨45, 8, 6, 6, 28⟩,
  ⟨45, 9, 6, 6, 40⟩,
  ⟨45, 32, 6, 4, 28⟩,
  ⟨45, 33, 6, 6, 40⟩,
  ⟨45, 36, 6, 6, 40⟩,
  ⟨45, 37, 6, 6, 44⟩,
  ⟨45, 40, 6, 6, 42⟩,
  ⟨45, 41, 6, 6, 44⟩,
  ⟨46, 2, 6, 6, 30⟩,
  ⟨46, 4, 6, 8, 28⟩,
  ⟨46, 8, 6, 6, 30⟩,
  ⟨46, 10, 6, 6, 44⟩,
  ⟨46, 32, 6, 4, 30⟩,
  ⟨46, 34, 6, 6, 42⟩,
  ⟨46, 36, 6, 8, 42⟩,
  ⟨46, 40, 6, 6, 44⟩,
  ⟨46, 42, 6, 8, 46⟩]

theorem erdos1011PriceS8L7Range32Keys :
    erdos1011PriceS8L7Range32Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 32 15 := by
  decide +kernel

theorem erdos1011PriceS8L7Range32Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range32Limit erdos1011PriceS8L7Range32Bad erdos1011PriceS8L7Range32Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range32Witness {R J : Nat}
    (hR : 32 ≤ R ∧ R < 47) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range32Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range32Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range32Keys
    erdos1011PriceS8L7Range32Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range32Witness
