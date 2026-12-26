import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1012Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1012Table : List Erdos1011PriceWitness := [
  ⟨1012, 4, 6, 2, 40⟩,
  ⟨1012, 16, 6, 4, 40⟩,
  ⟨1012, 20, 4, 4, 68⟩,
  ⟨1012, 32, 6, 6, 42⟩,
  ⟨1012, 36, 4, 6, 66⟩,
  ⟨1012, 64, 6, 4, 42⟩,
  ⟨1012, 68, 4, 4, 66⟩,
  ⟨1012, 80, 4, 4, 68⟩,
  ⟨1012, 84, 4, 6, 82⟩,
  ⟨1012, 128, 6, 6, 42⟩,
  ⟨1012, 132, 4, 6, 66⟩,
  ⟨1012, 144, 4, 6, 66⟩,
  ⟨1012, 148, 4, 6, 82⟩,
  ⟨1012, 160, 4, 6, 66⟩,
  ⟨1012, 164, 4, 6, 82⟩,
  ⟨1012, 192, 4, 6, 66⟩,
  ⟨1012, 196, 4, 6, 80⟩,
  ⟨1012, 208, 4, 6, 82⟩,
  ⟨1012, 212, 4, 6, 92⟩,
  ⟨1012, 256, 6, 6, 42⟩,
  ⟨1012, 260, 4, 6, 66⟩,
  ⟨1012, 272, 4, 6, 66⟩,
  ⟨1012, 276, 4, 6, 82⟩,
  ⟨1012, 288, 4, 6, 66⟩,
  ⟨1012, 292, 4, 6, 82⟩,
  ⟨1012, 320, 4, 6, 66⟩,
  ⟨1012, 324, 4, 6, 80⟩,
  ⟨1012, 336, 4, 6, 82⟩,
  ⟨1012, 340, 4, 6, 92⟩,
  ⟨1012, 384, 4, 6, 66⟩,
  ⟨1012, 388, 4, 6, 82⟩,
  ⟨1012, 400, 4, 8, 82⟩,
  ⟨1012, 404, 4, 8, 92⟩,
  ⟨1012, 416, 4, 8, 82⟩,
  ⟨1012, 420, 4, 8, 92⟩,
  ⟨1012, 448, 4, 8, 82⟩,
  ⟨1012, 452, 4, 8, 90⟩,
  ⟨1012, 464, 4, 8, 92⟩,
  ⟨1012, 468, 4, 8, 96⟩,
  ⟨1012, 512, 6, 6, 42⟩,
  ⟨1012, 516, 4, 6, 66⟩,
  ⟨1012, 528, 4, 6, 66⟩,
  ⟨1012, 532, 4, 6, 82⟩,
  ⟨1012, 544, 4, 6, 66⟩,
  ⟨1012, 548, 4, 6, 82⟩,
  ⟨1012, 576, 4, 6, 66⟩,
  ⟨1012, 580, 4, 6, 80⟩,
  ⟨1012, 592, 4, 6, 82⟩,
  ⟨1012, 596, 4, 6, 92⟩,
  ⟨1012, 640, 4, 6, 66⟩,
  ⟨1012, 644, 4, 6, 82⟩,
  ⟨1012, 656, 4, 8, 82⟩,
  ⟨1012, 660, 4, 8, 92⟩,
  ⟨1012, 672, 4, 8, 82⟩,
  ⟨1012, 676, 4, 8, 92⟩,
  ⟨1012, 704, 4, 8, 82⟩,
  ⟨1012, 708, 4, 8, 90⟩,
  ⟨1012, 720, 4, 8, 92⟩,
  ⟨1012, 724, 4, 8, 96⟩,
  ⟨1012, 768, 4, 6, 66⟩,
  ⟨1012, 772, 4, 6, 82⟩,
  ⟨1012, 784, 4, 8, 82⟩,
  ⟨1012, 788, 4, 8, 92⟩,
  ⟨1012, 800, 4, 8, 82⟩,
  ⟨1012, 804, 4, 8, 92⟩,
  ⟨1012, 832, 4, 8, 82⟩,
  ⟨1012, 836, 4, 8, 90⟩,
  ⟨1012, 848, 4, 8, 92⟩,
  ⟨1012, 852, 4, 8, 96⟩,
  ⟨1012, 896, 3, 9, 82⟩,
  ⟨1012, 900, 3, 9, 91⟩,
  ⟨1012, 912, 2, 10, 90⟩,
  ⟨1012, 916, 2, 10, 94⟩,
  ⟨1012, 928, 2, 10, 86⟩,
  ⟨1012, 932, 2, 10, 90⟩,
  ⟨1012, 960, 2, 10, 90⟩,
  ⟨1012, 964, 2, 10, 90⟩,
  ⟨1012, 976, 2, 10, 92⟩,
  ⟨1012, 980, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange1012Keys : erdos1011PriceS10A6L7EdgeRange1012Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1012Domain 1012 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1012Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1012Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1012 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1012Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1012Keys erdos1011PriceS10A6L7EdgeRange1012Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1012
