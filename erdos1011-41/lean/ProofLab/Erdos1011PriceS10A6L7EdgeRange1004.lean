import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1004Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1004Table : List Erdos1011PriceWitness := [
  ⟨1004, 4, 6, 4, 42⟩,
  ⟨1004, 8, 6, 4, 40⟩,
  ⟨1004, 32, 6, 4, 40⟩,
  ⟨1004, 36, 4, 4, 66⟩,
  ⟨1004, 40, 4, 4, 68⟩,
  ⟨1004, 64, 6, 4, 42⟩,
  ⟨1004, 68, 4, 6, 64⟩,
  ⟨1004, 72, 4, 4, 66⟩,
  ⟨1004, 128, 4, 6, 42⟩,
  ⟨1004, 132, 4, 6, 64⟩,
  ⟨1004, 136, 4, 6, 64⟩,
  ⟨1004, 160, 4, 6, 64⟩,
  ⟨1004, 164, 4, 6, 80⟩,
  ⟨1004, 168, 4, 6, 82⟩,
  ⟨1004, 192, 4, 6, 64⟩,
  ⟨1004, 196, 4, 6, 80⟩,
  ⟨1004, 200, 4, 6, 80⟩,
  ⟨1004, 256, 4, 6, 42⟩,
  ⟨1004, 260, 4, 6, 64⟩,
  ⟨1004, 264, 4, 6, 64⟩,
  ⟨1004, 288, 4, 6, 64⟩,
  ⟨1004, 292, 4, 6, 80⟩,
  ⟨1004, 296, 4, 6, 82⟩,
  ⟨1004, 320, 4, 6, 64⟩,
  ⟨1004, 324, 4, 6, 80⟩,
  ⟨1004, 328, 4, 6, 80⟩,
  ⟨1004, 384, 4, 6, 64⟩,
  ⟨1004, 388, 4, 8, 80⟩,
  ⟨1004, 392, 4, 8, 80⟩,
  ⟨1004, 416, 4, 8, 80⟩,
  ⟨1004, 420, 4, 8, 90⟩,
  ⟨1004, 424, 4, 8, 92⟩,
  ⟨1004, 448, 4, 8, 80⟩,
  ⟨1004, 452, 3, 9, 88⟩,
  ⟨1004, 456, 4, 8, 90⟩,
  ⟨1004, 512, 4, 6, 42⟩,
  ⟨1004, 516, 4, 6, 64⟩,
  ⟨1004, 520, 4, 6, 64⟩,
  ⟨1004, 544, 4, 6, 64⟩,
  ⟨1004, 548, 4, 6, 80⟩,
  ⟨1004, 552, 4, 6, 82⟩,
  ⟨1004, 576, 4, 6, 64⟩,
  ⟨1004, 580, 4, 6, 80⟩,
  ⟨1004, 584, 4, 6, 80⟩,
  ⟨1004, 640, 4, 6, 64⟩,
  ⟨1004, 644, 4, 8, 80⟩,
  ⟨1004, 648, 4, 8, 80⟩,
  ⟨1004, 672, 4, 8, 80⟩,
  ⟨1004, 676, 4, 8, 90⟩,
  ⟨1004, 680, 4, 8, 92⟩,
  ⟨1004, 704, 4, 8, 80⟩,
  ⟨1004, 708, 3, 9, 88⟩,
  ⟨1004, 712, 4, 8, 90⟩,
  ⟨1004, 768, 4, 6, 64⟩,
  ⟨1004, 772, 4, 8, 80⟩,
  ⟨1004, 776, 4, 8, 80⟩,
  ⟨1004, 800, 4, 8, 80⟩,
  ⟨1004, 804, 4, 8, 90⟩,
  ⟨1004, 808, 4, 8, 92⟩,
  ⟨1004, 832, 4, 8, 80⟩,
  ⟨1004, 836, 3, 9, 88⟩,
  ⟨1004, 840, 4, 8, 90⟩,
  ⟨1004, 896, 3, 9, 79⟩,
  ⟨1004, 900, 3, 10, 87⟩,
  ⟨1004, 904, 2, 10, 88⟩,
  ⟨1004, 928, 2, 10, 88⟩,
  ⟨1004, 932, 2, 10, 88⟩,
  ⟨1004, 936, 2, 10, 92⟩,
  ⟨1004, 960, 3, 10, 87⟩,
  ⟨1004, 964, 2, 10, 88⟩,
  ⟨1004, 968, 2, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange1004Keys : erdos1011PriceS10A6L7EdgeRange1004Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1004Domain 1004 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1004Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1004Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1004 {R J : Nat}
    (hR : 1004 ≤ R ∧ R < 1005) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1004Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1004Keys erdos1011PriceS10A6L7EdgeRange1004Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1004
