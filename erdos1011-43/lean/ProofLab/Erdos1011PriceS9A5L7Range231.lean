import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range231Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 6, 6, 36⟩,
  ⟨231, 2, 6, 6, 36⟩,
  ⟨231, 4, 6, 4, 36⟩,
  ⟨231, 5, 4, 6, 60⟩,
  ⟨231, 32, 6, 4, 36⟩,
  ⟨231, 33, 4, 6, 60⟩,
  ⟨231, 34, 4, 6, 60⟩,
  ⟨231, 36, 4, 6, 60⟩,
  ⟨231, 37, 4, 6, 72⟩,
  ⟨231, 64, 6, 6, 36⟩,
  ⟨231, 66, 4, 6, 60⟩,
  ⟨231, 68, 4, 6, 60⟩,
  ⟨231, 128, 6, 6, 36⟩,
  ⟨231, 129, 4, 6, 60⟩,
  ⟨231, 130, 4, 6, 60⟩,
  ⟨231, 132, 4, 6, 60⟩,
  ⟨231, 133, 4, 8, 72⟩,
  ⟨231, 160, 4, 6, 60⟩,
  ⟨231, 161, 4, 8, 72⟩,
  ⟨231, 162, 4, 8, 72⟩,
  ⟨231, 164, 4, 6, 72⟩,
  ⟨231, 165, 4, 8, 78⟩,
  ⟨231, 192, 4, 6, 60⟩,
  ⟨231, 194, 4, 8, 72⟩,
  ⟨231, 196, 4, 8, 72⟩,
  ⟨232, 8, 8, 6, 32⟩,
  ⟨232, 32, 8, 6, 34⟩,
  ⟨232, 40, 8, 8, 50⟩,
  ⟨232, 64, 8, 8, 34⟩,
  ⟨232, 72, 8, 8, 50⟩,
  ⟨232, 128, 6, 8, 34⟩,
  ⟨232, 136, 6, 8, 48⟩,
  ⟨232, 160, 6, 8, 48⟩,
  ⟨232, 168, 6, 10, 52⟩,
  ⟨232, 192, 6, 10, 46⟩,
  ⟨232, 200, 6, 10, 50⟩,
  ⟨233, 1, 6, 6, 40⟩,
  ⟨233, 8, 8, 4, 38⟩,
  ⟨233, 9, 6, 6, 58⟩,
  ⟨233, 32, 8, 6, 38⟩,
  ⟨233, 33, 6, 6, 60⟩,
  ⟨233, 40, 6, 6, 60⟩,
  ⟨233, 41, 6, 8, 68⟩,
  ⟨233, 64, 6, 8, 38⟩,
  ⟨233, 72, 6, 8, 58⟩,
  ⟨233, 128, 6, 8, 38⟩,
  ⟨233, 129, 6, 8, 58⟩,
  ⟨233, 136, 6, 8, 58⟩,
  ⟨233, 137, 6, 8, 66⟩,
  ⟨233, 160, 6, 8, 58⟩,
  ⟨233, 161, 6, 8, 68⟩,
  ⟨233, 168, 6, 8, 68⟩,
  ⟨233, 169, 6, 8, 68⟩,
  ⟨233, 192, 6, 8, 58⟩,
  ⟨233, 200, 4, 8, 68⟩,
  ⟨234, 2, 8, 4, 40⟩,
  ⟨234, 8, 8, 4, 40⟩,
  ⟨234, 10, 8, 6, 62⟩,
  ⟨234, 32, 8, 6, 42⟩,
  ⟨234, 34, 6, 6, 64⟩,
  ⟨234, 40, 6, 6, 66⟩,
  ⟨234, 42, 6, 6, 74⟩,
  ⟨234, 64, 8, 6, 42⟩,
  ⟨234, 66, 6, 6, 66⟩,
  ⟨234, 72, 6, 6, 64⟩,
  ⟨234, 74, 6, 6, 74⟩,
  ⟨234, 128, 6, 8, 38⟩,
  ⟨234, 130, 6, 8, 58⟩,
  ⟨234, 136, 6, 8, 58⟩,
  ⟨234, 138, 6, 8, 66⟩,
  ⟨234, 160, 4, 8, 58⟩,
  ⟨234, 162, 4, 8, 64⟩,
  ⟨234, 168, 4, 8, 66⟩,
  ⟨234, 170, 4, 8, 66⟩,
  ⟨234, 192, 4, 8, 58⟩,
  ⟨234, 194, 4, 8, 66⟩,
  ⟨234, 200, 4, 8, 64⟩,
  ⟨234, 202, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range231Keys : erdos1011PriceS9A5L7Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range231Domain 231 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range231Keys erdos1011PriceS9A5L7Range231Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range231
