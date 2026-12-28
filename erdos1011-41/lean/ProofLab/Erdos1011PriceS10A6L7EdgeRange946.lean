import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange946Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange946Table : List Erdos1011PriceWitness := [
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
  ⟨946, 898, 4, 10, 82⟩,
  ⟨946, 912, 3, 10, 82⟩,
  ⟨946, 914, 2, 10, 82⟩,
  ⟨946, 928, 3, 10, 82⟩,
  ⟨946, 930, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange946Keys : erdos1011PriceS10A6L7EdgeRange946Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange946Domain 946 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange946Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange946Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange946 {R J : Nat}
    (hR : 946 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange946Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange946Keys erdos1011PriceS10A6L7EdgeRange946Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange946
