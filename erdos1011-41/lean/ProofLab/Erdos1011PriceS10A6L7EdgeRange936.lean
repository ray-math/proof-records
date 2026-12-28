import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange936Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange936Table : List Erdos1011PriceWitness := [
  ⟨936, 8, 8, 4, 38⟩,
  ⟨936, 32, 8, 4, 38⟩,
  ⟨936, 40, 8, 6, 60⟩,
  ⟨936, 128, 8, 8, 40⟩,
  ⟨936, 136, 6, 8, 64⟩,
  ⟨936, 160, 6, 8, 64⟩,
  ⟨936, 168, 6, 8, 72⟩,
  ⟨936, 256, 8, 8, 40⟩,
  ⟨936, 264, 6, 8, 64⟩,
  ⟨936, 288, 6, 8, 64⟩,
  ⟨936, 296, 6, 8, 72⟩,
  ⟨936, 384, 6, 10, 62⟩,
  ⟨936, 392, 6, 10, 72⟩,
  ⟨936, 416, 6, 10, 72⟩,
  ⟨936, 424, 6, 10, 70⟩,
  ⟨936, 512, 8, 8, 40⟩,
  ⟨936, 520, 6, 8, 64⟩,
  ⟨936, 544, 6, 8, 64⟩,
  ⟨936, 552, 6, 8, 72⟩,
  ⟨936, 640, 6, 10, 62⟩,
  ⟨936, 648, 6, 10, 72⟩,
  ⟨936, 672, 6, 10, 72⟩,
  ⟨936, 680, 6, 10, 70⟩,
  ⟨936, 768, 6, 10, 62⟩,
  ⟨936, 776, 6, 10, 72⟩,
  ⟨936, 800, 6, 10, 72⟩,
  ⟨936, 808, 6, 10, 70⟩,
  ⟨936, 896, 4, 10, 64⟩,
  ⟨936, 904, 2, 10, 66⟩,
  ⟨936, 928, 2, 10, 66⟩,
  ⟨936, 936, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange936Keys : erdos1011PriceS10A6L7EdgeRange936Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange936Domain 936 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange936Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange936Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange936 {R J : Nat}
    (hR : 936 ≤ R ∧ R < 937) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange936Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange936Keys erdos1011PriceS10A6L7EdgeRange936Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange936
