import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange924Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange924Table : List Erdos1011PriceWitness := [
  ⟨924, 4, 6, 4, 36⟩,
  ⟨924, 8, 6, 6, 36⟩,
  ⟨924, 16, 6, 4, 36⟩,
  ⟨924, 20, 6, 6, 60⟩,
  ⟨924, 128, 6, 6, 36⟩,
  ⟨924, 132, 6, 6, 62⟩,
  ⟨924, 136, 4, 8, 64⟩,
  ⟨924, 144, 6, 6, 62⟩,
  ⟨924, 148, 4, 8, 78⟩,
  ⟨924, 256, 6, 6, 36⟩,
  ⟨924, 260, 6, 6, 62⟩,
  ⟨924, 264, 4, 8, 64⟩,
  ⟨924, 272, 6, 6, 62⟩,
  ⟨924, 276, 4, 8, 78⟩,
  ⟨924, 384, 4, 8, 64⟩,
  ⟨924, 388, 4, 8, 76⟩,
  ⟨924, 392, 4, 8, 76⟩,
  ⟨924, 400, 4, 8, 76⟩,
  ⟨924, 404, 4, 8, 84⟩,
  ⟨924, 512, 6, 6, 36⟩,
  ⟨924, 516, 6, 6, 62⟩,
  ⟨924, 520, 4, 8, 64⟩,
  ⟨924, 528, 6, 6, 62⟩,
  ⟨924, 532, 4, 8, 78⟩,
  ⟨924, 640, 4, 8, 64⟩,
  ⟨924, 644, 4, 8, 76⟩,
  ⟨924, 648, 4, 8, 76⟩,
  ⟨924, 656, 4, 8, 76⟩,
  ⟨924, 660, 4, 8, 84⟩,
  ⟨924, 768, 4, 8, 64⟩,
  ⟨924, 772, 4, 8, 76⟩,
  ⟨924, 776, 4, 8, 76⟩,
  ⟨924, 784, 4, 8, 76⟩,
  ⟨924, 788, 4, 8, 84⟩,
  ⟨924, 896, 4, 8, 76⟩,
  ⟨924, 900, 4, 10, 82⟩,
  ⟨924, 904, 3, 10, 82⟩,
  ⟨924, 912, 4, 10, 82⟩,
  ⟨924, 916, 4, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange924Keys : erdos1011PriceS10A6L7EdgeRange924Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange924Domain 924 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange924Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange924Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange924 {R J : Nat}
    (hR : 924 ≤ R ∧ R < 925) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange924Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange924Keys erdos1011PriceS10A6L7EdgeRange924Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange924
