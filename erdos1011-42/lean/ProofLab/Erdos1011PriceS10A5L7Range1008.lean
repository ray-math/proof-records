import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range1008Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range1008Table : List Erdos1011PriceWitness := [
  ⟨1008, 16, 6, 4, 36⟩,
  ⟨1008, 32, 6, 6, 36⟩,
  ⟨1008, 64, 6, 4, 36⟩,
  ⟨1008, 80, 6, 6, 60⟩,
  ⟨1008, 128, 6, 6, 36⟩,
  ⟨1008, 144, 6, 6, 62⟩,
  ⟨1008, 160, 4, 8, 64⟩,
  ⟨1008, 192, 6, 6, 62⟩,
  ⟨1008, 208, 4, 8, 78⟩,
  ⟨1008, 256, 6, 6, 36⟩,
  ⟨1008, 272, 6, 6, 62⟩,
  ⟨1008, 288, 4, 8, 64⟩,
  ⟨1008, 320, 6, 6, 62⟩,
  ⟨1008, 336, 4, 8, 78⟩,
  ⟨1008, 384, 4, 8, 64⟩,
  ⟨1008, 400, 4, 8, 76⟩,
  ⟨1008, 416, 4, 8, 76⟩,
  ⟨1008, 448, 4, 8, 76⟩,
  ⟨1008, 464, 4, 8, 84⟩,
  ⟨1008, 512, 6, 6, 36⟩,
  ⟨1008, 528, 6, 6, 62⟩,
  ⟨1008, 544, 4, 8, 64⟩,
  ⟨1008, 576, 6, 6, 62⟩,
  ⟨1008, 592, 4, 8, 78⟩,
  ⟨1008, 640, 4, 8, 64⟩,
  ⟨1008, 656, 4, 8, 76⟩,
  ⟨1008, 672, 4, 8, 76⟩,
  ⟨1008, 704, 4, 8, 76⟩,
  ⟨1008, 720, 4, 8, 84⟩,
  ⟨1008, 768, 4, 8, 64⟩,
  ⟨1008, 784, 4, 8, 76⟩,
  ⟨1008, 800, 4, 8, 76⟩,
  ⟨1008, 832, 4, 8, 76⟩,
  ⟨1008, 848, 4, 8, 84⟩,
  ⟨1008, 896, 4, 8, 76⟩,
  ⟨1008, 912, 4, 10, 80⟩,
  ⟨1008, 928, 3, 10, 76⟩,
  ⟨1008, 960, 4, 10, 80⟩,
  ⟨1008, 976, 4, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range1008Keys : erdos1011PriceS10A5L7Range1008Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range1008Domain 1008 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range1008Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range1008Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range1008 {R J : Nat}
    (hR : 1008 ≤ R ∧ R < 1009) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range1008Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range1008Keys erdos1011PriceS10A5L7Range1008Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range1008
