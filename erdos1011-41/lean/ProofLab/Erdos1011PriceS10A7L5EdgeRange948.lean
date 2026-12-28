import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange948Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange948Table : List Erdos1011PriceWitness := [
  ⟨948, 4, 8, 4, 46⟩,
  ⟨948, 16, 8, 4, 46⟩,
  ⟨948, 20, 6, 6, 76⟩,
  ⟨948, 32, 8, 8, 48⟩,
  ⟨948, 36, 6, 8, 76⟩,
  ⟨948, 48, 6, 8, 76⟩,
  ⟨948, 52, 6, 8, 90⟩,
  ⟨948, 128, 8, 8, 48⟩,
  ⟨948, 132, 6, 8, 76⟩,
  ⟨948, 144, 6, 8, 76⟩,
  ⟨948, 148, 6, 8, 90⟩,
  ⟨948, 160, 6, 8, 76⟩,
  ⟨948, 164, 6, 8, 92⟩,
  ⟨948, 176, 6, 8, 92⟩,
  ⟨948, 180, 6, 10, 96⟩,
  ⟨948, 256, 8, 8, 48⟩,
  ⟨948, 260, 6, 8, 76⟩,
  ⟨948, 272, 6, 8, 76⟩,
  ⟨948, 276, 6, 8, 90⟩,
  ⟨948, 288, 6, 8, 76⟩,
  ⟨948, 292, 6, 8, 92⟩,
  ⟨948, 304, 6, 8, 92⟩,
  ⟨948, 308, 6, 10, 96⟩,
  ⟨948, 384, 6, 8, 76⟩,
  ⟨948, 388, 6, 8, 92⟩,
  ⟨948, 400, 6, 8, 92⟩,
  ⟨948, 404, 6, 10, 96⟩,
  ⟨948, 416, 4, 10, 92⟩,
  ⟨948, 420, 4, 10, 98⟩,
  ⟨948, 432, 4, 10, 98⟩,
  ⟨948, 436, 6, 10, 94⟩,
  ⟨948, 512, 8, 8, 48⟩,
  ⟨948, 516, 6, 8, 76⟩,
  ⟨948, 528, 6, 8, 76⟩,
  ⟨948, 532, 6, 8, 90⟩,
  ⟨948, 544, 6, 8, 76⟩,
  ⟨948, 548, 6, 8, 92⟩,
  ⟨948, 560, 6, 8, 92⟩,
  ⟨948, 564, 6, 10, 96⟩,
  ⟨948, 640, 6, 8, 76⟩,
  ⟨948, 644, 6, 8, 92⟩,
  ⟨948, 656, 6, 8, 92⟩,
  ⟨948, 660, 6, 10, 96⟩,
  ⟨948, 672, 4, 10, 92⟩,
  ⟨948, 676, 4, 10, 98⟩,
  ⟨948, 688, 4, 10, 98⟩,
  ⟨948, 692, 6, 10, 94⟩,
  ⟨948, 768, 6, 8, 76⟩,
  ⟨948, 772, 6, 8, 92⟩,
  ⟨948, 784, 6, 8, 92⟩,
  ⟨948, 788, 6, 10, 96⟩,
  ⟨948, 800, 4, 10, 92⟩,
  ⟨948, 804, 4, 10, 98⟩,
  ⟨948, 816, 4, 10, 98⟩,
  ⟨948, 820, 6, 10, 94⟩,
  ⟨948, 896, 4, 10, 92⟩,
  ⟨948, 900, 4, 10, 98⟩,
  ⟨948, 912, 4, 10, 98⟩,
  ⟨948, 916, 6, 10, 94⟩,
  ⟨948, 928, 2, 12, 86⟩,
  ⟨948, 932, 2, 12, 84⟩,
  ⟨948, 944, 2, 12, 84⟩,
  ⟨948, 948, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange948Keys : erdos1011PriceS10A7L5EdgeRange948Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange948Domain 948 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange948Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange948Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange948 {R J : Nat}
    (hR : 948 ≤ R ∧ R < 949) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange948Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange948Keys erdos1011PriceS10A7L5EdgeRange948Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange948
