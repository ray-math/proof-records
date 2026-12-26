import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange940Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange940Table : List Erdos1011PriceWitness := [
  ⟨940, 4, 6, 6, 44⟩,
  ⟨940, 8, 6, 6, 44⟩,
  ⟨940, 32, 6, 6, 44⟩,
  ⟨940, 36, 6, 8, 70⟩,
  ⟨940, 40, 6, 8, 70⟩,
  ⟨940, 128, 6, 6, 44⟩,
  ⟨940, 132, 6, 8, 70⟩,
  ⟨940, 136, 6, 8, 70⟩,
  ⟨940, 160, 6, 8, 70⟩,
  ⟨940, 164, 6, 8, 88⟩,
  ⟨940, 168, 6, 8, 88⟩,
  ⟨940, 256, 6, 6, 44⟩,
  ⟨940, 260, 6, 8, 70⟩,
  ⟨940, 264, 6, 8, 70⟩,
  ⟨940, 288, 6, 8, 70⟩,
  ⟨940, 292, 6, 8, 88⟩,
  ⟨940, 296, 6, 8, 88⟩,
  ⟨940, 384, 6, 8, 70⟩,
  ⟨940, 388, 6, 8, 88⟩,
  ⟨940, 392, 6, 8, 88⟩,
  ⟨940, 416, 4, 10, 88⟩,
  ⟨940, 420, 4, 10, 94⟩,
  ⟨940, 424, 4, 10, 94⟩,
  ⟨940, 512, 6, 6, 44⟩,
  ⟨940, 516, 6, 8, 70⟩,
  ⟨940, 520, 6, 8, 70⟩,
  ⟨940, 544, 6, 8, 70⟩,
  ⟨940, 548, 6, 8, 88⟩,
  ⟨940, 552, 6, 8, 88⟩,
  ⟨940, 640, 6, 8, 70⟩,
  ⟨940, 644, 6, 8, 88⟩,
  ⟨940, 648, 6, 8, 88⟩,
  ⟨940, 672, 4, 10, 88⟩,
  ⟨940, 676, 4, 10, 94⟩,
  ⟨940, 680, 4, 10, 94⟩,
  ⟨940, 768, 6, 8, 70⟩,
  ⟨940, 772, 6, 8, 88⟩,
  ⟨940, 776, 6, 8, 88⟩,
  ⟨940, 800, 4, 10, 88⟩,
  ⟨940, 804, 4, 10, 94⟩,
  ⟨940, 808, 4, 10, 94⟩,
  ⟨940, 896, 4, 10, 88⟩,
  ⟨940, 900, 4, 10, 94⟩,
  ⟨940, 904, 4, 10, 94⟩,
  ⟨940, 928, 4, 12, 90⟩,
  ⟨940, 932, 2, 12, 90⟩,
  ⟨940, 936, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange940Keys : erdos1011PriceS10A7L5EdgeRange940Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange940Domain 940 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange940Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange940Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange940 {R J : Nat}
    (hR : 940 ≤ R ∧ R < 941) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange940Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange940Keys erdos1011PriceS10A7L5EdgeRange940Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange940
