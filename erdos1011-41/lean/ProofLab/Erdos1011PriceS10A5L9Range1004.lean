import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1004Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1004Table : List Erdos1011PriceWitness := [
  ⟨1004, 4, 6, 4, 42⟩,
  ⟨1004, 8, 6, 4, 40⟩,
  ⟨1004, 32, 6, 4, 40⟩,
  ⟨1004, 36, 4, 4, 66⟩,
  ⟨1004, 40, 4, 4, 68⟩,
  ⟨1004, 64, 4, 6, 42⟩,
  ⟨1004, 68, 4, 6, 64⟩,
  ⟨1004, 72, 4, 6, 64⟩,
  ⟨1004, 128, 4, 6, 42⟩,
  ⟨1004, 132, 4, 6, 64⟩,
  ⟨1004, 136, 4, 6, 64⟩,
  ⟨1004, 160, 4, 6, 64⟩,
  ⟨1004, 164, 4, 6, 80⟩,
  ⟨1004, 168, 4, 6, 82⟩,
  ⟨1004, 256, 6, 4, 42⟩,
  ⟨1004, 260, 4, 6, 64⟩,
  ⟨1004, 264, 4, 4, 66⟩,
  ⟨1004, 288, 4, 4, 66⟩,
  ⟨1004, 292, 4, 6, 78⟩,
  ⟨1004, 296, 4, 6, 82⟩,
  ⟨1004, 320, 4, 6, 64⟩,
  ⟨1004, 324, 4, 6, 80⟩,
  ⟨1004, 328, 4, 6, 80⟩,
  ⟨1004, 512, 4, 6, 42⟩,
  ⟨1004, 516, 4, 6, 64⟩,
  ⟨1004, 520, 4, 6, 64⟩,
  ⟨1004, 544, 4, 6, 64⟩,
  ⟨1004, 548, 4, 6, 80⟩,
  ⟨1004, 552, 4, 6, 82⟩,
  ⟨1004, 576, 4, 6, 64⟩,
  ⟨1004, 580, 3, 8, 80⟩,
  ⟨1004, 584, 4, 8, 80⟩,
  ⟨1004, 640, 4, 6, 64⟩,
  ⟨1004, 644, 4, 8, 80⟩,
  ⟨1004, 648, 4, 8, 80⟩,
  ⟨1004, 672, 4, 8, 80⟩,
  ⟨1004, 676, 3, 8, 90⟩,
  ⟨1004, 680, 4, 8, 92⟩,
  ⟨1004, 768, 4, 6, 64⟩,
  ⟨1004, 772, 4, 6, 80⟩,
  ⟨1004, 776, 4, 6, 80⟩,
  ⟨1004, 800, 4, 6, 80⟩,
  ⟨1004, 804, 3, 8, 88⟩,
  ⟨1004, 808, 4, 8, 92⟩,
  ⟨1004, 832, 4, 8, 80⟩,
  ⟨1004, 836, 3, 8, 87⟩,
  ⟨1004, 840, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range1004Keys : erdos1011PriceS10A5L9Range1004Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1004Domain 1004 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1004Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1004Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1004 {R J : Nat}
    (hR : 1004 ≤ R ∧ R < 1005) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1004Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1004Keys erdos1011PriceS10A5L9Range1004Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1004
