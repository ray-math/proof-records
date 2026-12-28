import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range782Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range782Table : List Erdos1011PriceWitness := [
  ⟨782, 2, 8, 6, 38⟩,
  ⟨782, 4, 6, 8, 40⟩,
  ⟨782, 8, 8, 6, 40⟩,
  ⟨782, 10, 6, 6, 64⟩,
  ⟨782, 256, 8, 4, 38⟩,
  ⟨782, 258, 8, 6, 62⟩,
  ⟨782, 260, 6, 8, 60⟩,
  ⟨782, 264, 6, 6, 62⟩,
  ⟨782, 266, 6, 8, 72⟩,
  ⟨782, 512, 6, 8, 40⟩,
  ⟨782, 514, 6, 8, 60⟩,
  ⟨782, 516, 6, 10, 58⟩,
  ⟨782, 520, 6, 8, 60⟩,
  ⟨782, 522, 6, 8, 70⟩,
  ⟨782, 768, 6, 8, 60⟩,
  ⟨782, 770, 6, 8, 70⟩,
  ⟨782, 772, 6, 10, 68⟩,
  ⟨782, 776, 6, 8, 68⟩,
  ⟨782, 778, 6, 10, 70⟩,
  ⟨783, 1, 6, 6, 36⟩,
  ⟨783, 2, 6, 6, 36⟩,
  ⟨783, 4, 6, 6, 36⟩,
  ⟨783, 5, 4, 8, 64⟩,
  ⟨783, 8, 6, 4, 36⟩,
  ⟨783, 9, 6, 6, 62⟩,
  ⟨783, 10, 6, 6, 62⟩,
  ⟨783, 256, 6, 4, 36⟩,
  ⟨783, 258, 6, 6, 62⟩,
  ⟨783, 260, 6, 6, 62⟩,
  ⟨783, 264, 6, 6, 60⟩,
  ⟨783, 266, 4, 8, 78⟩,
  ⟨783, 512, 6, 6, 36⟩,
  ⟨783, 513, 4, 8, 64⟩,
  ⟨783, 514, 4, 8, 64⟩,
  ⟨783, 516, 4, 8, 64⟩,
  ⟨783, 517, 4, 8, 76⟩,
  ⟨783, 520, 6, 6, 62⟩,
  ⟨783, 521, 4, 8, 76⟩,
  ⟨783, 522, 4, 8, 76⟩,
  ⟨783, 768, 6, 6, 62⟩,
  ⟨783, 770, 4, 8, 76⟩,
  ⟨783, 772, 4, 8, 76⟩,
  ⟨783, 776, 4, 8, 78⟩,
  ⟨783, 778, 4, 8, 84⟩,
  ⟨784, 16, 10, 8, 28⟩,
  ⟨784, 256, 10, 8, 28⟩,
  ⟨784, 272, 10, 8, 36⟩,
  ⟨784, 512, 8, 10, 26⟩,
  ⟨784, 528, 6, 10, 36⟩,
  ⟨784, 768, 6, 10, 36⟩,
  ⟨784, 784, 0, 10, 30⟩,
  ⟨785, 1, 8, 8, 34⟩,
  ⟨785, 16, 8, 6, 32⟩,
  ⟨785, 17, 8, 8, 50⟩,
  ⟨785, 256, 8, 8, 34⟩,
  ⟨785, 272, 8, 8, 50⟩,
  ⟨785, 512, 8, 8, 34⟩,
  ⟨785, 513, 6, 10, 48⟩,
  ⟨785, 528, 6, 8, 50⟩,
  ⟨785, 529, 6, 10, 52⟩,
  ⟨785, 768, 6, 10, 48⟩,
  ⟨785, 784, 6, 10, 52⟩,
  ⟨786, 2, 8, 6, 36⟩,
  ⟨786, 16, 8, 8, 36⟩,
  ⟨786, 18, 8, 8, 52⟩,
  ⟨786, 256, 8, 6, 34⟩,
  ⟨786, 258, 8, 8, 52⟩,
  ⟨786, 272, 8, 8, 52⟩,
  ⟨786, 274, 8, 8, 52⟩,
  ⟨786, 512, 6, 10, 34⟩,
  ⟨786, 514, 6, 10, 48⟩,
  ⟨786, 528, 6, 10, 46⟩,
  ⟨786, 530, 6, 10, 48⟩,
  ⟨786, 768, 6, 8, 50⟩,
  ⟨786, 770, 6, 10, 52⟩,
  ⟨786, 784, 6, 10, 50⟩,
  ⟨786, 786, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range782Keys : erdos1011PriceS10A5L9Range782Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range782Domain 782 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range782Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range782Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range782 {R J : Nat}
    (hR : 782 ≤ R ∧ R < 787) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range782Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range782Keys erdos1011PriceS10A5L9Range782Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range782
