import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1000Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange1000Table : List Erdos1011PriceWitness := [
  ⟨1000, 8, 6, 4, 34⟩,
  ⟨1000, 32, 6, 6, 36⟩,
  ⟨1000, 40, 6, 6, 60⟩,
  ⟨1000, 64, 6, 6, 36⟩,
  ⟨1000, 72, 6, 6, 60⟩,
  ⟨1000, 96, 6, 8, 64⟩,
  ⟨1000, 104, 4, 8, 78⟩,
  ⟨1000, 128, 6, 6, 36⟩,
  ⟨1000, 136, 6, 6, 60⟩,
  ⟨1000, 160, 6, 8, 64⟩,
  ⟨1000, 168, 4, 8, 78⟩,
  ⟨1000, 192, 6, 8, 64⟩,
  ⟨1000, 200, 4, 8, 78⟩,
  ⟨1000, 224, 4, 8, 78⟩,
  ⟨1000, 232, 4, 10, 84⟩,
  ⟨1000, 256, 6, 6, 36⟩,
  ⟨1000, 264, 6, 6, 60⟩,
  ⟨1000, 288, 6, 8, 64⟩,
  ⟨1000, 296, 4, 8, 78⟩,
  ⟨1000, 320, 6, 8, 64⟩,
  ⟨1000, 328, 4, 8, 78⟩,
  ⟨1000, 352, 4, 8, 78⟩,
  ⟨1000, 360, 4, 10, 84⟩,
  ⟨1000, 384, 6, 8, 64⟩,
  ⟨1000, 392, 4, 8, 78⟩,
  ⟨1000, 416, 4, 8, 78⟩,
  ⟨1000, 424, 4, 10, 84⟩,
  ⟨1000, 448, 4, 8, 78⟩,
  ⟨1000, 456, 4, 10, 84⟩,
  ⟨1000, 480, 4, 10, 84⟩,
  ⟨1000, 488, 4, 10, 86⟩,
  ⟨1000, 512, 6, 6, 36⟩,
  ⟨1000, 520, 6, 6, 60⟩,
  ⟨1000, 544, 6, 8, 64⟩,
  ⟨1000, 552, 4, 8, 78⟩,
  ⟨1000, 576, 6, 8, 64⟩,
  ⟨1000, 584, 4, 8, 78⟩,
  ⟨1000, 608, 4, 8, 78⟩,
  ⟨1000, 616, 4, 10, 84⟩,
  ⟨1000, 640, 6, 8, 64⟩,
  ⟨1000, 648, 4, 8, 78⟩,
  ⟨1000, 672, 4, 8, 78⟩,
  ⟨1000, 680, 4, 10, 84⟩,
  ⟨1000, 704, 4, 8, 78⟩,
  ⟨1000, 712, 4, 10, 84⟩,
  ⟨1000, 736, 4, 10, 84⟩,
  ⟨1000, 744, 4, 10, 86⟩,
  ⟨1000, 768, 6, 8, 64⟩,
  ⟨1000, 776, 4, 8, 78⟩,
  ⟨1000, 800, 4, 8, 78⟩,
  ⟨1000, 808, 4, 10, 84⟩,
  ⟨1000, 832, 4, 8, 78⟩,
  ⟨1000, 840, 4, 10, 84⟩,
  ⟨1000, 864, 4, 10, 84⟩,
  ⟨1000, 872, 4, 10, 86⟩,
  ⟨1000, 896, 4, 8, 78⟩,
  ⟨1000, 904, 4, 10, 84⟩,
  ⟨1000, 928, 4, 10, 84⟩,
  ⟨1000, 936, 4, 10, 86⟩,
  ⟨1000, 960, 4, 10, 84⟩,
  ⟨1000, 968, 4, 10, 86⟩,
  ⟨1000, 992, 0, 12, 70⟩,
  ⟨1000, 1000, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange1000Keys : erdos1011PriceS10A6L5StarRange1000Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1000Domain 1000 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1000Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1000Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1000 {R J : Nat}
    (hR : 1000 ≤ R ∧ R < 1001) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1000Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1000Keys erdos1011PriceS10A6L5StarRange1000Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1000
