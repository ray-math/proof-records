import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange948Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange948Table : List Erdos1011PriceWitness := [
  ⟨948, 4, 6, 4, 40⟩,
  ⟨948, 16, 6, 4, 42⟩,
  ⟨948, 20, 6, 6, 66⟩,
  ⟨948, 32, 6, 6, 42⟩,
  ⟨948, 36, 6, 6, 66⟩,
  ⟨948, 128, 6, 6, 42⟩,
  ⟨948, 132, 6, 6, 66⟩,
  ⟨948, 144, 6, 6, 68⟩,
  ⟨948, 148, 6, 8, 82⟩,
  ⟨948, 160, 6, 8, 68⟩,
  ⟨948, 164, 6, 8, 82⟩,
  ⟨948, 256, 6, 6, 42⟩,
  ⟨948, 260, 6, 6, 66⟩,
  ⟨948, 272, 6, 6, 68⟩,
  ⟨948, 276, 6, 8, 82⟩,
  ⟨948, 288, 6, 8, 68⟩,
  ⟨948, 292, 6, 8, 82⟩,
  ⟨948, 384, 4, 8, 68⟩,
  ⟨948, 388, 4, 8, 80⟩,
  ⟨948, 400, 4, 8, 80⟩,
  ⟨948, 404, 4, 8, 88⟩,
  ⟨948, 416, 4, 8, 80⟩,
  ⟨948, 420, 4, 8, 86⟩,
  ⟨948, 512, 6, 6, 42⟩,
  ⟨948, 516, 6, 6, 66⟩,
  ⟨948, 528, 6, 6, 68⟩,
  ⟨948, 532, 6, 8, 82⟩,
  ⟨948, 544, 6, 8, 68⟩,
  ⟨948, 548, 6, 8, 82⟩,
  ⟨948, 640, 4, 8, 68⟩,
  ⟨948, 644, 4, 8, 80⟩,
  ⟨948, 656, 4, 8, 80⟩,
  ⟨948, 660, 4, 8, 88⟩,
  ⟨948, 672, 4, 8, 80⟩,
  ⟨948, 676, 4, 8, 86⟩,
  ⟨948, 768, 4, 8, 68⟩,
  ⟨948, 772, 4, 8, 80⟩,
  ⟨948, 784, 4, 8, 80⟩,
  ⟨948, 788, 4, 8, 88⟩,
  ⟨948, 800, 4, 8, 80⟩,
  ⟨948, 804, 4, 8, 86⟩,
  ⟨948, 896, 4, 10, 74⟩,
  ⟨948, 900, 4, 10, 80⟩,
  ⟨948, 912, 3, 10, 79⟩,
  ⟨948, 916, 2, 10, 82⟩,
  ⟨948, 928, 3, 10, 78⟩,
  ⟨948, 932, 2, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange948Keys : erdos1011PriceS10A6L7EdgeRange948Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange948Domain 948 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange948Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange948Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange948 {R J : Nat}
    (hR : 948 ≤ R ∧ R < 949) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange948Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange948Keys erdos1011PriceS10A6L7EdgeRange948Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange948
