import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange952Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange952Table : List Erdos1011PriceWitness := [
  ⟨952, 8, 6, 4, 36⟩,
  ⟨952, 16, 6, 6, 36⟩,
  ⟨952, 32, 6, 4, 36⟩,
  ⟨952, 40, 6, 6, 60⟩,
  ⟨952, 128, 6, 6, 36⟩,
  ⟨952, 136, 6, 6, 62⟩,
  ⟨952, 144, 4, 8, 64⟩,
  ⟨952, 160, 6, 6, 62⟩,
  ⟨952, 168, 4, 8, 78⟩,
  ⟨952, 256, 6, 6, 36⟩,
  ⟨952, 264, 6, 6, 62⟩,
  ⟨952, 272, 4, 8, 64⟩,
  ⟨952, 288, 6, 6, 62⟩,
  ⟨952, 296, 4, 8, 78⟩,
  ⟨952, 384, 4, 8, 64⟩,
  ⟨952, 392, 4, 8, 76⟩,
  ⟨952, 400, 4, 8, 76⟩,
  ⟨952, 416, 4, 8, 76⟩,
  ⟨952, 424, 4, 8, 84⟩,
  ⟨952, 512, 6, 6, 36⟩,
  ⟨952, 520, 6, 6, 62⟩,
  ⟨952, 528, 4, 8, 64⟩,
  ⟨952, 544, 6, 6, 62⟩,
  ⟨952, 552, 4, 8, 78⟩,
  ⟨952, 640, 4, 8, 64⟩,
  ⟨952, 648, 4, 8, 76⟩,
  ⟨952, 656, 4, 8, 76⟩,
  ⟨952, 672, 4, 8, 76⟩,
  ⟨952, 680, 4, 8, 84⟩,
  ⟨952, 768, 4, 8, 64⟩,
  ⟨952, 776, 4, 8, 76⟩,
  ⟨952, 784, 4, 8, 76⟩,
  ⟨952, 800, 4, 8, 76⟩,
  ⟨952, 808, 4, 8, 84⟩,
  ⟨952, 896, 4, 8, 76⟩,
  ⟨952, 904, 4, 10, 82⟩,
  ⟨952, 912, 3, 10, 82⟩,
  ⟨952, 928, 4, 10, 82⟩,
  ⟨952, 936, 4, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange952Keys : erdos1011PriceS10A6L7EdgeRange952Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange952Domain 952 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange952Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange952Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange952 {R J : Nat}
    (hR : 952 ≤ R ∧ R < 953) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange952Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange952Keys erdos1011PriceS10A6L7EdgeRange952Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange952
