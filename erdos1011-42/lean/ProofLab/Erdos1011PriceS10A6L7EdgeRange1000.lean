import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1000Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1000Table : List Erdos1011PriceWitness := [
  ⟨1000, 8, 6, 4, 40⟩,
  ⟨1000, 32, 6, 4, 42⟩,
  ⟨1000, 40, 6, 6, 66⟩,
  ⟨1000, 64, 6, 6, 42⟩,
  ⟨1000, 72, 6, 6, 66⟩,
  ⟨1000, 128, 6, 6, 42⟩,
  ⟨1000, 136, 6, 6, 66⟩,
  ⟨1000, 160, 6, 6, 68⟩,
  ⟨1000, 168, 6, 8, 82⟩,
  ⟨1000, 192, 6, 8, 68⟩,
  ⟨1000, 200, 6, 8, 82⟩,
  ⟨1000, 256, 6, 6, 42⟩,
  ⟨1000, 264, 6, 6, 66⟩,
  ⟨1000, 288, 6, 6, 68⟩,
  ⟨1000, 296, 6, 8, 82⟩,
  ⟨1000, 320, 6, 8, 68⟩,
  ⟨1000, 328, 6, 8, 82⟩,
  ⟨1000, 384, 4, 8, 68⟩,
  ⟨1000, 392, 4, 8, 80⟩,
  ⟨1000, 416, 4, 8, 80⟩,
  ⟨1000, 424, 4, 8, 88⟩,
  ⟨1000, 448, 4, 8, 80⟩,
  ⟨1000, 456, 4, 8, 86⟩,
  ⟨1000, 512, 6, 6, 42⟩,
  ⟨1000, 520, 6, 6, 66⟩,
  ⟨1000, 544, 6, 6, 68⟩,
  ⟨1000, 552, 6, 8, 82⟩,
  ⟨1000, 576, 6, 8, 68⟩,
  ⟨1000, 584, 6, 8, 82⟩,
  ⟨1000, 640, 4, 8, 68⟩,
  ⟨1000, 648, 4, 8, 80⟩,
  ⟨1000, 672, 4, 8, 80⟩,
  ⟨1000, 680, 4, 8, 88⟩,
  ⟨1000, 704, 4, 8, 80⟩,
  ⟨1000, 712, 4, 8, 86⟩,
  ⟨1000, 768, 4, 8, 68⟩,
  ⟨1000, 776, 4, 8, 80⟩,
  ⟨1000, 800, 4, 8, 80⟩,
  ⟨1000, 808, 4, 8, 88⟩,
  ⟨1000, 832, 4, 8, 80⟩,
  ⟨1000, 840, 4, 8, 86⟩,
  ⟨1000, 896, 4, 10, 74⟩,
  ⟨1000, 904, 4, 10, 80⟩,
  ⟨1000, 928, 3, 10, 79⟩,
  ⟨1000, 936, 2, 10, 82⟩,
  ⟨1000, 960, 3, 10, 78⟩,
  ⟨1000, 968, 2, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange1000Keys : erdos1011PriceS10A6L7EdgeRange1000Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1000Domain 1000 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1000Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1000Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1000 {R J : Nat}
    (hR : 1000 ≤ R ∧ R < 1001) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1000Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1000Keys erdos1011PriceS10A6L7EdgeRange1000Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1000
