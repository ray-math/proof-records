import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1016Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1016Table : List Erdos1011PriceWitness := [
  ⟨1016, 8, 4, 4, 38⟩,
  ⟨1016, 16, 4, 4, 38⟩,
  ⟨1016, 32, 4, 4, 38⟩,
  ⟨1016, 40, 4, 6, 60⟩,
  ⟨1016, 64, 4, 4, 38⟩,
  ⟨1016, 72, 4, 4, 60⟩,
  ⟨1016, 80, 4, 6, 60⟩,
  ⟨1016, 128, 4, 4, 38⟩,
  ⟨1016, 136, 4, 6, 60⟩,
  ⟨1016, 144, 4, 6, 60⟩,
  ⟨1016, 160, 4, 6, 60⟩,
  ⟨1016, 168, 4, 6, 78⟩,
  ⟨1016, 192, 4, 6, 60⟩,
  ⟨1016, 200, 4, 6, 76⟩,
  ⟨1016, 208, 4, 6, 78⟩,
  ⟨1016, 256, 4, 4, 38⟩,
  ⟨1016, 264, 4, 6, 60⟩,
  ⟨1016, 272, 4, 6, 60⟩,
  ⟨1016, 288, 4, 6, 60⟩,
  ⟨1016, 296, 4, 6, 78⟩,
  ⟨1016, 320, 4, 6, 60⟩,
  ⟨1016, 328, 4, 6, 76⟩,
  ⟨1016, 336, 4, 6, 78⟩,
  ⟨1016, 384, 4, 6, 60⟩,
  ⟨1016, 392, 4, 6, 78⟩,
  ⟨1016, 400, 4, 8, 78⟩,
  ⟨1016, 416, 4, 8, 78⟩,
  ⟨1016, 424, 4, 8, 90⟩,
  ⟨1016, 448, 4, 6, 78⟩,
  ⟨1016, 456, 4, 8, 88⟩,
  ⟨1016, 464, 4, 8, 90⟩,
  ⟨1016, 512, 4, 4, 38⟩,
  ⟨1016, 520, 4, 6, 60⟩,
  ⟨1016, 528, 4, 6, 60⟩,
  ⟨1016, 544, 4, 6, 60⟩,
  ⟨1016, 552, 4, 6, 78⟩,
  ⟨1016, 576, 4, 6, 60⟩,
  ⟨1016, 584, 4, 6, 76⟩,
  ⟨1016, 592, 4, 6, 78⟩,
  ⟨1016, 640, 4, 6, 60⟩,
  ⟨1016, 648, 4, 6, 78⟩,
  ⟨1016, 656, 4, 8, 78⟩,
  ⟨1016, 672, 4, 8, 78⟩,
  ⟨1016, 680, 4, 8, 90⟩,
  ⟨1016, 704, 4, 6, 78⟩,
  ⟨1016, 712, 4, 8, 88⟩,
  ⟨1016, 720, 4, 8, 90⟩,
  ⟨1016, 768, 4, 6, 60⟩,
  ⟨1016, 776, 4, 6, 78⟩,
  ⟨1016, 784, 4, 8, 78⟩,
  ⟨1016, 800, 4, 8, 78⟩,
  ⟨1016, 808, 4, 8, 90⟩,
  ⟨1016, 832, 4, 6, 78⟩,
  ⟨1016, 840, 4, 8, 88⟩,
  ⟨1016, 848, 4, 8, 90⟩,
  ⟨1016, 896, 4, 8, 78⟩,
  ⟨1016, 904, 3, 9, 89⟩,
  ⟨1016, 912, 3, 10, 88⟩,
  ⟨1016, 928, 3, 10, 88⟩,
  ⟨1016, 936, 2, 10, 94⟩,
  ⟨1016, 960, 3, 9, 89⟩,
  ⟨1016, 968, 2, 10, 92⟩,
  ⟨1016, 976, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange1016Keys : erdos1011PriceS10A6L7EdgeRange1016Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1016Domain 1016 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1016Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1016Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1016 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1017) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1016Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1016Keys erdos1011PriceS10A6L7EdgeRange1016Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1016
