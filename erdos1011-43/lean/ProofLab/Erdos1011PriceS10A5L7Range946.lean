import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range946Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range946Table : List Erdos1011PriceWitness := [
  ⟨946, 2, 6, 4, 36⟩,
  ⟨946, 16, 6, 6, 36⟩,
  ⟨946, 18, 6, 6, 60⟩,
  ⟨946, 32, 6, 6, 36⟩,
  ⟨946, 34, 6, 6, 60⟩,
  ⟨946, 128, 6, 6, 36⟩,
  ⟨946, 130, 6, 6, 62⟩,
  ⟨946, 144, 6, 6, 64⟩,
  ⟨946, 146, 6, 8, 78⟩,
  ⟨946, 160, 6, 6, 64⟩,
  ⟨946, 162, 6, 8, 78⟩,
  ⟨946, 256, 6, 6, 36⟩,
  ⟨946, 258, 6, 6, 62⟩,
  ⟨946, 272, 6, 6, 64⟩,
  ⟨946, 274, 6, 8, 78⟩,
  ⟨946, 288, 6, 6, 64⟩,
  ⟨946, 290, 6, 8, 78⟩,
  ⟨946, 384, 6, 8, 64⟩,
  ⟨946, 386, 4, 8, 78⟩,
  ⟨946, 400, 4, 8, 78⟩,
  ⟨946, 402, 4, 8, 84⟩,
  ⟨946, 416, 4, 8, 78⟩,
  ⟨946, 418, 4, 8, 84⟩,
  ⟨946, 512, 6, 6, 36⟩,
  ⟨946, 514, 6, 6, 62⟩,
  ⟨946, 528, 6, 6, 64⟩,
  ⟨946, 530, 6, 8, 78⟩,
  ⟨946, 544, 6, 6, 64⟩,
  ⟨946, 546, 6, 8, 78⟩,
  ⟨946, 640, 6, 8, 64⟩,
  ⟨946, 642, 4, 8, 78⟩,
  ⟨946, 656, 4, 8, 78⟩,
  ⟨946, 658, 4, 8, 84⟩,
  ⟨946, 672, 4, 8, 78⟩,
  ⟨946, 674, 4, 8, 84⟩,
  ⟨946, 768, 6, 8, 64⟩,
  ⟨946, 770, 4, 8, 78⟩,
  ⟨946, 784, 4, 8, 78⟩,
  ⟨946, 786, 4, 8, 84⟩,
  ⟨946, 800, 4, 8, 78⟩,
  ⟨946, 802, 4, 8, 84⟩,
  ⟨946, 896, 4, 10, 76⟩,
  ⟨946, 898, 4, 10, 80⟩,
  ⟨946, 912, 3, 10, 78⟩,
  ⟨946, 914, 2, 10, 74⟩,
  ⟨946, 928, 3, 10, 78⟩,
  ⟨946, 930, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range946Keys : erdos1011PriceS10A5L7Range946Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range946Domain 946 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range946Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range946Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range946 {R J : Nat}
    (hR : 946 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range946Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range946Keys erdos1011PriceS10A5L7Range946Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range946
