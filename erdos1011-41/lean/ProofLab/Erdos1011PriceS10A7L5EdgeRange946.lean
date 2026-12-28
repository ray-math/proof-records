import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange946Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange946Table : List Erdos1011PriceWitness := [
  ⟨946, 2, 8, 4, 46⟩,
  ⟨946, 16, 8, 4, 46⟩,
  ⟨946, 18, 6, 6, 76⟩,
  ⟨946, 32, 8, 8, 48⟩,
  ⟨946, 34, 6, 8, 76⟩,
  ⟨946, 48, 6, 8, 76⟩,
  ⟨946, 50, 6, 8, 90⟩,
  ⟨946, 128, 8, 8, 48⟩,
  ⟨946, 130, 6, 8, 76⟩,
  ⟨946, 144, 6, 8, 76⟩,
  ⟨946, 146, 6, 8, 90⟩,
  ⟨946, 160, 6, 8, 76⟩,
  ⟨946, 162, 6, 8, 92⟩,
  ⟨946, 176, 6, 8, 92⟩,
  ⟨946, 178, 6, 10, 96⟩,
  ⟨946, 256, 8, 8, 48⟩,
  ⟨946, 258, 6, 8, 76⟩,
  ⟨946, 272, 6, 8, 76⟩,
  ⟨946, 274, 6, 8, 90⟩,
  ⟨946, 288, 6, 8, 76⟩,
  ⟨946, 290, 6, 8, 92⟩,
  ⟨946, 304, 6, 8, 92⟩,
  ⟨946, 306, 6, 10, 96⟩,
  ⟨946, 384, 6, 8, 76⟩,
  ⟨946, 386, 6, 8, 92⟩,
  ⟨946, 400, 6, 8, 92⟩,
  ⟨946, 402, 6, 10, 96⟩,
  ⟨946, 416, 4, 10, 92⟩,
  ⟨946, 418, 4, 10, 98⟩,
  ⟨946, 432, 4, 10, 98⟩,
  ⟨946, 434, 6, 10, 94⟩,
  ⟨946, 512, 8, 8, 48⟩,
  ⟨946, 514, 6, 8, 76⟩,
  ⟨946, 528, 6, 8, 76⟩,
  ⟨946, 530, 6, 8, 90⟩,
  ⟨946, 544, 6, 8, 76⟩,
  ⟨946, 546, 6, 8, 92⟩,
  ⟨946, 560, 6, 8, 92⟩,
  ⟨946, 562, 6, 10, 96⟩,
  ⟨946, 640, 6, 8, 76⟩,
  ⟨946, 642, 6, 8, 92⟩,
  ⟨946, 656, 6, 8, 92⟩,
  ⟨946, 658, 6, 10, 96⟩,
  ⟨946, 672, 4, 10, 92⟩,
  ⟨946, 674, 4, 10, 98⟩,
  ⟨946, 688, 4, 10, 98⟩,
  ⟨946, 690, 6, 10, 94⟩,
  ⟨946, 768, 6, 8, 76⟩,
  ⟨946, 770, 6, 8, 92⟩,
  ⟨946, 784, 6, 8, 92⟩,
  ⟨946, 786, 6, 10, 96⟩,
  ⟨946, 800, 4, 10, 92⟩,
  ⟨946, 802, 4, 10, 98⟩,
  ⟨946, 816, 4, 10, 98⟩,
  ⟨946, 818, 6, 10, 94⟩,
  ⟨946, 896, 4, 10, 92⟩,
  ⟨946, 898, 4, 10, 98⟩,
  ⟨946, 912, 4, 10, 98⟩,
  ⟨946, 914, 6, 10, 94⟩,
  ⟨946, 928, 2, 12, 86⟩,
  ⟨946, 930, 2, 12, 84⟩,
  ⟨946, 944, 2, 12, 84⟩,
  ⟨946, 946, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange946Keys : erdos1011PriceS10A7L5EdgeRange946Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange946Domain 946 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange946Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange946Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange946 {R J : Nat}
    (hR : 946 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange946Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange946Keys erdos1011PriceS10A7L5EdgeRange946Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange946
