import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range941Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range941Table : List Erdos1011PriceWitness := [
  ⟨941, 1, 6, 4, 46⟩,
  ⟨941, 4, 6, 4, 46⟩,
  ⟨941, 5, 5, 6, 78⟩,
  ⟨941, 8, 6, 4, 46⟩,
  ⟨941, 9, 5, 6, 76⟩,
  ⟨941, 32, 6, 2, 44⟩,
  ⟨941, 33, 6, 4, 74⟩,
  ⟨941, 36, 6, 4, 74⟩,
  ⟨941, 37, 4, 6, 94⟩,
  ⟨941, 40, 6, 4, 76⟩,
  ⟨941, 41, 4, 6, 92⟩,
  ⟨941, 128, 6, 4, 46⟩,
  ⟨941, 129, 5, 6, 76⟩,
  ⟨941, 132, 5, 6, 76⟩,
  ⟨941, 133, 4, 6, 94⟩,
  ⟨941, 136, 5, 6, 76⟩,
  ⟨941, 137, 4, 6, 90⟩,
  ⟨941, 160, 6, 4, 76⟩,
  ⟨941, 161, 4, 6, 92⟩,
  ⟨941, 164, 4, 6, 92⟩,
  ⟨941, 165, 4, 6, 102⟩,
  ⟨941, 168, 4, 6, 94⟩,
  ⟨941, 169, 4, 6, 100⟩,
  ⟨941, 256, 6, 6, 46⟩,
  ⟨941, 260, 4, 6, 72⟩,
  ⟨941, 264, 4, 6, 72⟩,
  ⟨941, 288, 4, 6, 72⟩,
  ⟨941, 292, 4, 6, 86⟩,
  ⟨941, 296, 4, 6, 88⟩,
  ⟨941, 512, 6, 6, 46⟩,
  ⟨941, 513, 4, 6, 72⟩,
  ⟨941, 516, 4, 6, 72⟩,
  ⟨941, 517, 4, 8, 88⟩,
  ⟨941, 520, 4, 6, 72⟩,
  ⟨941, 521, 4, 8, 86⟩,
  ⟨941, 544, 4, 6, 72⟩,
  ⟨941, 545, 4, 6, 86⟩,
  ⟨941, 548, 4, 6, 86⟩,
  ⟨941, 549, 4, 8, 96⟩,
  ⟨941, 552, 4, 6, 88⟩,
  ⟨941, 553, 4, 8, 94⟩,
  ⟨941, 640, 4, 6, 72⟩,
  ⟨941, 641, 4, 8, 86⟩,
  ⟨941, 644, 4, 8, 86⟩,
  ⟨941, 645, 4, 8, 96⟩,
  ⟨941, 648, 4, 8, 86⟩,
  ⟨941, 649, 4, 8, 92⟩,
  ⟨941, 672, 4, 6, 88⟩,
  ⟨941, 673, 4, 8, 94⟩,
  ⟨941, 676, 4, 8, 94⟩,
  ⟨941, 677, 4, 8, 98⟩,
  ⟨941, 680, 4, 8, 96⟩,
  ⟨941, 681, 4, 8, 96⟩,
  ⟨941, 768, 4, 8, 66⟩,
  ⟨941, 772, 3, 8, 80⟩,
  ⟨941, 776, 3, 8, 82⟩,
  ⟨941, 800, 4, 8, 82⟩,
  ⟨941, 804, 3, 8, 87⟩,
  ⟨941, 808, 3, 8, 91⟩]

theorem erdos1011PriceS10A5L9Range941Keys : erdos1011PriceS10A5L9Range941Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range941Domain 941 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range941Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range941Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range941 {R J : Nat}
    (hR : 941 ≤ R ∧ R < 942) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range941Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range941Keys erdos1011PriceS10A5L9Range941Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range941
