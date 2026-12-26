import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1008Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1008Table : List Erdos1011PriceWitness := [
  ⟨1008, 16, 6, 4, 34⟩,
  ⟨1008, 32, 6, 6, 36⟩,
  ⟨1008, 48, 6, 6, 60⟩,
  ⟨1008, 64, 6, 6, 36⟩,
  ⟨1008, 80, 6, 6, 60⟩,
  ⟨1008, 96, 6, 8, 64⟩,
  ⟨1008, 112, 4, 8, 78⟩,
  ⟨1008, 128, 6, 6, 36⟩,
  ⟨1008, 144, 6, 6, 60⟩,
  ⟨1008, 160, 6, 8, 64⟩,
  ⟨1008, 176, 4, 8, 78⟩,
  ⟨1008, 192, 6, 8, 64⟩,
  ⟨1008, 208, 4, 8, 78⟩,
  ⟨1008, 224, 4, 8, 78⟩,
  ⟨1008, 240, 4, 10, 84⟩,
  ⟨1008, 256, 6, 6, 36⟩,
  ⟨1008, 272, 6, 6, 60⟩,
  ⟨1008, 288, 6, 8, 64⟩,
  ⟨1008, 304, 4, 8, 78⟩,
  ⟨1008, 320, 6, 8, 64⟩,
  ⟨1008, 336, 4, 8, 78⟩,
  ⟨1008, 352, 4, 8, 78⟩,
  ⟨1008, 368, 4, 10, 84⟩,
  ⟨1008, 384, 6, 8, 64⟩,
  ⟨1008, 400, 4, 8, 78⟩,
  ⟨1008, 416, 4, 8, 78⟩,
  ⟨1008, 432, 4, 10, 84⟩,
  ⟨1008, 448, 4, 8, 78⟩,
  ⟨1008, 464, 4, 10, 84⟩,
  ⟨1008, 480, 4, 10, 84⟩,
  ⟨1008, 496, 4, 10, 86⟩,
  ⟨1008, 512, 6, 6, 36⟩,
  ⟨1008, 528, 6, 6, 60⟩,
  ⟨1008, 544, 6, 8, 64⟩,
  ⟨1008, 560, 4, 8, 78⟩,
  ⟨1008, 576, 6, 8, 64⟩,
  ⟨1008, 592, 4, 8, 78⟩,
  ⟨1008, 608, 4, 8, 78⟩,
  ⟨1008, 624, 4, 10, 84⟩,
  ⟨1008, 640, 6, 8, 64⟩,
  ⟨1008, 656, 4, 8, 78⟩,
  ⟨1008, 672, 4, 8, 78⟩,
  ⟨1008, 688, 4, 10, 84⟩,
  ⟨1008, 704, 4, 8, 78⟩,
  ⟨1008, 720, 4, 10, 84⟩,
  ⟨1008, 736, 4, 10, 84⟩,
  ⟨1008, 752, 4, 10, 86⟩,
  ⟨1008, 768, 6, 8, 64⟩,
  ⟨1008, 784, 4, 8, 78⟩,
  ⟨1008, 800, 4, 8, 78⟩,
  ⟨1008, 816, 4, 10, 84⟩,
  ⟨1008, 832, 4, 8, 78⟩,
  ⟨1008, 848, 4, 10, 84⟩,
  ⟨1008, 864, 4, 10, 84⟩,
  ⟨1008, 880, 4, 10, 86⟩,
  ⟨1008, 896, 4, 8, 78⟩,
  ⟨1008, 912, 4, 10, 84⟩,
  ⟨1008, 928, 4, 10, 84⟩,
  ⟨1008, 944, 4, 10, 86⟩,
  ⟨1008, 960, 4, 10, 84⟩,
  ⟨1008, 976, 4, 10, 86⟩,
  ⟨1008, 992, 0, 12, 80⟩,
  ⟨1008, 1008, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange1008Keys : erdos1011PriceS10A7L5EdgeRange1008Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1008Domain 1008 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1008Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1008Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1008 {R J : Nat}
    (hR : 1008 ≤ R ∧ R < 1009) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1008Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1008Keys erdos1011PriceS10A7L5EdgeRange1008Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1008
