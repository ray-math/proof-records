import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange940Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange940Table : List Erdos1011PriceWitness := [
  ⟨940, 4, 6, 6, 42⟩,
  ⟨940, 8, 6, 4, 42⟩,
  ⟨940, 32, 6, 4, 40⟩,
  ⟨940, 36, 6, 6, 66⟩,
  ⟨940, 40, 6, 6, 66⟩,
  ⟨940, 128, 6, 6, 42⟩,
  ⟨940, 132, 6, 8, 68⟩,
  ⟨940, 136, 6, 6, 68⟩,
  ⟨940, 160, 6, 6, 66⟩,
  ⟨940, 164, 6, 8, 82⟩,
  ⟨940, 168, 6, 8, 82⟩,
  ⟨940, 256, 6, 6, 42⟩,
  ⟨940, 260, 6, 8, 68⟩,
  ⟨940, 264, 6, 6, 68⟩,
  ⟨940, 288, 6, 6, 66⟩,
  ⟨940, 292, 6, 8, 82⟩,
  ⟨940, 296, 6, 8, 82⟩,
  ⟨940, 384, 4, 8, 68⟩,
  ⟨940, 388, 4, 8, 80⟩,
  ⟨940, 392, 4, 8, 80⟩,
  ⟨940, 416, 4, 8, 80⟩,
  ⟨940, 420, 4, 8, 86⟩,
  ⟨940, 424, 4, 8, 88⟩,
  ⟨940, 512, 6, 6, 42⟩,
  ⟨940, 516, 6, 8, 68⟩,
  ⟨940, 520, 6, 6, 68⟩,
  ⟨940, 544, 6, 6, 66⟩,
  ⟨940, 548, 6, 8, 82⟩,
  ⟨940, 552, 6, 8, 82⟩,
  ⟨940, 640, 4, 8, 68⟩,
  ⟨940, 644, 4, 8, 80⟩,
  ⟨940, 648, 4, 8, 80⟩,
  ⟨940, 672, 4, 8, 80⟩,
  ⟨940, 676, 4, 8, 86⟩,
  ⟨940, 680, 4, 8, 88⟩,
  ⟨940, 768, 4, 8, 68⟩,
  ⟨940, 772, 4, 8, 80⟩,
  ⟨940, 776, 4, 8, 80⟩,
  ⟨940, 800, 4, 8, 80⟩,
  ⟨940, 804, 4, 8, 86⟩,
  ⟨940, 808, 4, 8, 88⟩,
  ⟨940, 896, 4, 10, 74⟩,
  ⟨940, 900, 3, 10, 78⟩,
  ⟨940, 904, 3, 10, 79⟩,
  ⟨940, 928, 4, 10, 80⟩,
  ⟨940, 932, 2, 10, 78⟩,
  ⟨940, 936, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange940Keys : erdos1011PriceS10A6L7EdgeRange940Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange940Domain 940 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange940Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange940Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange940 {R J : Nat}
    (hR : 940 ≤ R ∧ R < 941) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange940Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange940Keys erdos1011PriceS10A6L7EdgeRange940Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange940
