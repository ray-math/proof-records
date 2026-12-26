import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range74Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range74Table : List Erdos1011PriceWitness := [
  ⟨74, 2, 10, 8, 28⟩,
  ⟨74, 8, 8, 8, 30⟩,
  ⟨74, 10, 8, 10, 40⟩,
  ⟨74, 64, 8, 10, 28⟩,
  ⟨74, 66, 8, 10, 38⟩,
  ⟨74, 72, 8, 10, 36⟩,
  ⟨74, 74, 0, 10, 30⟩,
  ⟨75, 1, 8, 10, 36⟩,
  ⟨75, 2, 8, 8, 38⟩,
  ⟨75, 8, 8, 8, 38⟩,
  ⟨75, 9, 8, 10, 54⟩,
  ⟨75, 10, 8, 8, 58⟩,
  ⟨75, 64, 8, 8, 38⟩,
  ⟨75, 65, 8, 10, 52⟩,
  ⟨75, 66, 8, 8, 56⟩,
  ⟨75, 72, 8, 8, 54⟩,
  ⟨75, 73, 8, 10, 54⟩,
  ⟨75, 74, 8, 10, 58⟩,
  ⟨76, 4, 10, 10, 30⟩,
  ⟨76, 8, 10, 10, 30⟩,
  ⟨76, 64, 10, 8, 30⟩,
  ⟨76, 68, 10, 10, 40⟩,
  ⟨76, 72, 8, 10, 40⟩,
  ⟨77, 1, 8, 8, 38⟩,
  ⟨77, 4, 8, 8, 38⟩,
  ⟨77, 5, 8, 8, 58⟩,
  ⟨77, 8, 8, 10, 36⟩,
  ⟨77, 9, 8, 10, 54⟩,
  ⟨77, 64, 8, 8, 38⟩,
  ⟨77, 65, 8, 8, 54⟩,
  ⟨77, 68, 8, 8, 56⟩,
  ⟨77, 69, 8, 10, 58⟩,
  ⟨77, 72, 8, 10, 52⟩,
  ⟨77, 73, 8, 10, 54⟩,
  ⟨78, 2, 8, 8, 38⟩,
  ⟨78, 4, 8, 10, 36⟩,
  ⟨78, 8, 8, 8, 38⟩,
  ⟨78, 10, 8, 10, 56⟩,
  ⟨78, 64, 8, 8, 38⟩,
  ⟨78, 66, 8, 8, 56⟩,
  ⟨78, 68, 8, 10, 54⟩,
  ⟨78, 72, 8, 8, 54⟩,
  ⟨78, 74, 8, 10, 58⟩,
  ⟨79, 1, 8, 8, 40⟩,
  ⟨79, 2, 8, 8, 40⟩,
  ⟨79, 4, 8, 8, 40⟩,
  ⟨79, 5, 8, 8, 68⟩,
  ⟨79, 8, 8, 8, 40⟩,
  ⟨79, 9, 8, 8, 66⟩,
  ⟨79, 10, 8, 8, 68⟩,
  ⟨79, 64, 8, 6, 40⟩,
  ⟨79, 65, 8, 8, 64⟩,
  ⟨79, 66, 8, 8, 66⟩,
  ⟨79, 68, 8, 8, 66⟩,
  ⟨79, 69, 6, 10, 78⟩,
  ⟨79, 72, 8, 8, 64⟩,
  ⟨79, 73, 8, 8, 74⟩,
  ⟨79, 74, 6, 10, 78⟩,
  ⟨80, 16, 8, 8, 20⟩,
  ⟨80, 64, 8, 8, 20⟩,
  ⟨80, 80, 0, 10, 20⟩,
  ⟨81, 1, 8, 10, 28⟩,
  ⟨81, 16, 10, 8, 28⟩,
  ⟨81, 17, 8, 10, 38⟩,
  ⟨81, 64, 8, 8, 30⟩,
  ⟨81, 65, 8, 10, 36⟩,
  ⟨81, 80, 8, 10, 40⟩,
  ⟨81, 81, 0, 10, 30⟩,
  ⟨82, 2, 8, 10, 28⟩,
  ⟨82, 16, 8, 8, 30⟩,
  ⟨82, 18, 8, 10, 36⟩,
  ⟨82, 64, 10, 8, 28⟩,
  ⟨82, 66, 8, 10, 38⟩,
  ⟨82, 80, 8, 10, 40⟩,
  ⟨82, 82, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range74Keys : erdos1011PriceS10A5L9Range74Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range74Domain 74 9 := by decide +kernel

theorem erdos1011PriceS10A5L9Range74Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range74Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range74 {R J : Nat}
    (hR : 74 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range74Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range74Keys erdos1011PriceS10A5L9Range74Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range74
