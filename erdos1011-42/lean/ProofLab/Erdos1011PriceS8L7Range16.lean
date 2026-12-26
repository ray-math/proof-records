import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7Range16Limit (R : Nat) : Nat :=
  2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7Range16Bad : List (Nat × Nat) := []

def erdos1011PriceS8L7Range16Table : List Erdos1011PriceWitness :=
  [
  ⟨16, 16, 0, 8, 8⟩,
  ⟨17, 1, 8, 8, 16⟩,
  ⟨17, 16, 8, 8, 16⟩,
  ⟨17, 17, 0, 8, 16⟩,
  ⟨18, 2, 8, 8, 16⟩,
  ⟨18, 16, 8, 8, 16⟩,
  ⟨18, 18, 0, 8, 16⟩,
  ⟨19, 1, 8, 8, 24⟩,
  ⟨19, 2, 8, 8, 24⟩,
  ⟨19, 16, 8, 6, 24⟩,
  ⟨19, 17, 6, 8, 32⟩,
  ⟨19, 18, 6, 8, 32⟩,
  ⟨20, 4, 6, 6, 16⟩,
  ⟨20, 16, 6, 6, 16⟩,
  ⟨20, 20, 0, 8, 16⟩,
  ⟨21, 1, 6, 6, 22⟩,
  ⟨21, 4, 6, 6, 22⟩,
  ⟨21, 5, 6, 6, 30⟩,
  ⟨21, 16, 6, 6, 22⟩,
  ⟨21, 17, 4, 6, 28⟩,
  ⟨21, 20, 6, 6, 30⟩,
  ⟨21, 21, 0, 8, 24⟩,
  ⟨22, 2, 6, 8, 22⟩,
  ⟨22, 4, 6, 6, 24⟩,
  ⟨22, 16, 8, 6, 22⟩,
  ⟨22, 18, 6, 8, 30⟩,
  ⟨22, 20, 6, 8, 32⟩,
  ⟨23, 1, 6, 6, 30⟩,
  ⟨23, 2, 6, 8, 28⟩,
  ⟨23, 4, 6, 6, 30⟩,
  ⟨23, 5, 6, 6, 44⟩,
  ⟨23, 16, 6, 4, 30⟩,
  ⟨23, 17, 6, 6, 42⟩,
  ⟨23, 18, 6, 8, 42⟩,
  ⟨23, 20, 6, 6, 44⟩,
  ⟨23, 21, 6, 8, 46⟩,
  ⟨24, 8, 8, 8, 16⟩,
  ⟨24, 16, 8, 8, 16⟩,
  ⟨25, 1, 8, 6, 24⟩,
  ⟨25, 8, 8, 8, 24⟩,
  ⟨25, 9, 6, 8, 32⟩,
  ⟨25, 16, 8, 8, 24⟩,
  ⟨25, 17, 6, 8, 32⟩,
  ⟨26, 2, 8, 6, 22⟩,
  ⟨26, 8, 6, 6, 24⟩,
  ⟨26, 10, 6, 8, 32⟩,
  ⟨26, 16, 6, 8, 22⟩,
  ⟨26, 18, 6, 8, 30⟩,
  ⟨27, 1, 6, 6, 28⟩,
  ⟨27, 2, 6, 6, 28⟩,
  ⟨27, 8, 6, 6, 28⟩,
  ⟨27, 9, 6, 6, 42⟩,
  ⟨27, 10, 6, 6, 44⟩,
  ⟨27, 16, 6, 6, 28⟩,
  ⟨27, 17, 4, 8, 40⟩,
  ⟨27, 18, 6, 6, 42⟩,
  ⟨28, 4, 8, 6, 24⟩,
  ⟨28, 8, 6, 8, 24⟩,
  ⟨28, 16, 8, 6, 24⟩,
  ⟨28, 20, 8, 8, 32⟩,
  ⟨29, 1, 6, 4, 30⟩,
  ⟨29, 4, 6, 6, 30⟩,
  ⟨29, 5, 6, 6, 44⟩,
  ⟨29, 8, 6, 8, 28⟩,
  ⟨29, 9, 6, 8, 42⟩,
  ⟨29, 16, 6, 6, 30⟩,
  ⟨29, 17, 6, 6, 42⟩,
  ⟨29, 20, 6, 6, 44⟩,
  ⟨29, 21, 6, 8, 46⟩,
  ⟨30, 2, 6, 6, 28⟩,
  ⟨30, 4, 6, 6, 28⟩,
  ⟨30, 8, 6, 6, 28⟩,
  ⟨30, 10, 6, 8, 42⟩,
  ⟨30, 16, 6, 6, 28⟩,
  ⟨30, 18, 6, 6, 42⟩,
  ⟨30, 20, 6, 8, 42⟩,
  ⟨31, 1, 6, 4, 30⟩,
  ⟨31, 2, 6, 6, 30⟩,
  ⟨31, 4, 6, 6, 30⟩,
  ⟨31, 5, 4, 6, 48⟩,
  ⟨31, 8, 6, 6, 30⟩,
  ⟨31, 9, 4, 6, 48⟩,
  ⟨31, 10, 4, 6, 48⟩,
  ⟨31, 16, 6, 4, 30⟩,
  ⟨31, 17, 4, 6, 48⟩,
  ⟨31, 18, 4, 6, 48⟩,
  ⟨31, 20, 4, 6, 48⟩,
  ⟨31, 21, 4, 6, 56⟩]

theorem erdos1011PriceS8L7Range16Keys :
    erdos1011PriceS8L7Range16Table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange (erdos1011CapUniverse 8 7 4) 16 16 := by
  decide +kernel

theorem erdos1011PriceS8L7Range16Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4)
      erdos1011PriceS8L7Range16Limit erdos1011PriceS8L7Range16Bad erdos1011PriceS8L7Range16Table = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range16Witness {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7Range16Limit R ∨ (R,J) ∈ erdos1011PriceS8L7Range16Bad) :=
  erdos1011_price_witness_of_range erdos1011PriceS8L7Range16Keys
    erdos1011PriceS8L7Range16Check hR hJ hsub

#print axioms erdos1011PriceS8L7Range16Witness
