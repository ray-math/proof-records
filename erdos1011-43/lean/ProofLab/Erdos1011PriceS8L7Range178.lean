import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range178Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range178Bad : List (Nat × Nat) := []

def erdos1011PriceS8L7Range178Table : List Erdos1011PriceWitness :=
  [
  ⟨178, 2, 6, 4, 24⟩,
  ⟨178, 16, 6, 6, 24⟩,
  ⟨178, 18, 6, 6, 36⟩,
  ⟨178, 32, 6, 6, 24⟩,
  ⟨178, 34, 6, 6, 36⟩,
  ⟨178, 128, 6, 6, 24⟩,
  ⟨178, 130, 4, 6, 38⟩,
  ⟨178, 144, 4, 6, 38⟩,
  ⟨178, 146, 4, 8, 40⟩,
  ⟨178, 160, 4, 6, 38⟩,
  ⟨178, 162, 4, 8, 40⟩,
  ⟨179, 1, 4, 4, 28⟩,
  ⟨179, 2, 4, 4, 28⟩,
  ⟨179, 16, 4, 4, 28⟩,
  ⟨179, 17, 4, 4, 42⟩,
  ⟨179, 18, 4, 6, 40⟩,
  ⟨179, 32, 4, 4, 28⟩,
  ⟨179, 33, 4, 4, 44⟩,
  ⟨179, 34, 4, 4, 42⟩,
  ⟨179, 128, 4, 6, 26⟩,
  ⟨179, 129, 4, 6, 40⟩,
  ⟨179, 130, 4, 6, 40⟩,
  ⟨179, 144, 4, 6, 40⟩,
  ⟨179, 145, 3, 6, 47⟩,
  ⟨179, 146, 3, 6, 46⟩,
  ⟨179, 160, 4, 6, 40⟩,
  ⟨179, 161, 3, 6, 50⟩,
  ⟨179, 162, 3, 6, 47⟩,
  ⟨180, 4, 6, 4, 24⟩,
  ⟨180, 16, 6, 4, 26⟩,
  ⟨180, 20, 6, 6, 38⟩,
  ⟨180, 32, 6, 6, 26⟩,
  ⟨180, 36, 6, 6, 38⟩,
  ⟨180, 128, 4, 6, 26⟩,
  ⟨180, 132, 4, 6, 36⟩,
  ⟨180, 144, 4, 6, 36⟩,
  ⟨180, 148, 4, 8, 40⟩,
  ⟨180, 160, 4, 8, 34⟩,
  ⟨180, 164, 4, 8, 38⟩,
  ⟨181, 1, 6, 2, 30⟩,
  ⟨181, 4, 6, 2, 30⟩,
  ⟨181, 5, 4, 4, 46⟩,
  ⟨181, 16, 6, 4, 32⟩,
  ⟨181, 17, 4, 4, 46⟩,
  ⟨181, 20, 4, 4, 48⟩,
  ⟨181, 21, 4, 4, 54⟩,
  ⟨181, 32, 6, 4, 32⟩,
  ⟨181, 33, 4, 4, 48⟩,
  ⟨181, 36, 4, 4, 46⟩,
  ⟨181, 37, 4, 4, 54⟩,
  ⟨181, 128, 4, 6, 28⟩,
  ⟨181, 129, 4, 6, 42⟩,
  ⟨181, 132, 4, 6, 42⟩,
  ⟨181, 133, 2, 6, 48⟩,
  ⟨181, 144, 3, 6, 41⟩,
  ⟨181, 145, 2, 6, 44⟩,
  ⟨181, 148, 2, 6, 48⟩,
  ⟨181, 149, 0, 8, 48⟩,
  ⟨181, 160, 3, 6, 41⟩,
  ⟨181, 161, 2, 6, 48⟩,
  ⟨181, 164, 2, 6, 44⟩,
  ⟨181, 165, 0, 8, 48⟩,
  ⟨182, 2, 4, 4, 28⟩,
  ⟨182, 4, 4, 4, 28⟩,
  ⟨182, 16, 4, 4, 28⟩,
  ⟨182, 18, 4, 4, 42⟩,
  ⟨182, 20, 4, 4, 44⟩,
  ⟨182, 32, 4, 4, 28⟩,
  ⟨182, 34, 4, 6, 40⟩,
  ⟨182, 36, 4, 4, 42⟩,
  ⟨182, 128, 4, 6, 26⟩,
  ⟨182, 130, 4, 6, 40⟩,
  ⟨182, 132, 4, 6, 40⟩,
  ⟨182, 144, 4, 6, 40⟩,
  ⟨182, 146, 3, 6, 47⟩,
  ⟨182, 148, 3, 6, 50⟩,
  ⟨182, 160, 4, 6, 40⟩,
  ⟨182, 162, 3, 6, 46⟩,
  ⟨182, 164, 3, 6, 47⟩]

theorem erdos1011PriceS8L7Range178Keys :
    erdos1011PriceS8L7Range178Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 178 5 := by
  decide +kernel

theorem erdos1011PriceS8L7Range178Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range178Limit erdos1011PriceS8L7Range178Bad erdos1011PriceS8L7Range178Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range178Witness {R J : Nat}
    (hR : 178 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range178Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range178Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range178Keys
    erdos1011PriceS8L7Range178Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range178Witness
