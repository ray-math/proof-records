import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange573Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange573Table : List Erdos1011PriceWitness := [
  ⟨573, 1, 8, 4, 52⟩,
  ⟨573, 4, 8, 6, 54⟩,
  ⟨573, 5, 8, 6, 86⟩,
  ⟨573, 8, 8, 8, 54⟩,
  ⟨573, 9, 8, 8, 86⟩,
  ⟨573, 16, 8, 8, 54⟩,
  ⟨573, 17, 8, 8, 86⟩,
  ⟨573, 20, 8, 8, 88⟩,
  ⟨573, 21, 8, 8, 106⟩,
  ⟨573, 32, 8, 6, 54⟩,
  ⟨573, 33, 8, 6, 86⟩,
  ⟨573, 36, 8, 8, 86⟩,
  ⟨573, 37, 8, 8, 104⟩,
  ⟨573, 40, 8, 8, 88⟩,
  ⟨573, 41, 8, 8, 106⟩,
  ⟨573, 512, 8, 8, 54⟩,
  ⟨573, 513, 8, 8, 86⟩,
  ⟨573, 516, 8, 8, 88⟩,
  ⟨573, 517, 8, 8, 106⟩,
  ⟨573, 520, 6, 10, 86⟩,
  ⟨573, 521, 6, 10, 102⟩,
  ⟨573, 528, 6, 10, 86⟩,
  ⟨573, 529, 6, 10, 102⟩,
  ⟨573, 532, 6, 10, 102⟩,
  ⟨573, 533, 6, 10, 108⟩,
  ⟨573, 544, 8, 8, 88⟩,
  ⟨573, 545, 8, 8, 106⟩,
  ⟨573, 548, 8, 10, 106⟩,
  ⟨573, 549, 8, 10, 110⟩,
  ⟨573, 552, 6, 10, 102⟩,
  ⟨573, 553, 6, 10, 108⟩,
  ⟨574, 2, 8, 6, 48⟩,
  ⟨574, 4, 8, 8, 48⟩,
  ⟨574, 8, 8, 8, 48⟩,
  ⟨574, 10, 6, 8, 80⟩,
  ⟨574, 16, 8, 8, 48⟩,
  ⟨574, 18, 6, 8, 80⟩,
  ⟨574, 20, 6, 8, 80⟩,
  ⟨574, 32, 8, 6, 48⟩,
  ⟨574, 34, 6, 8, 80⟩,
  ⟨574, 36, 6, 8, 80⟩,
  ⟨574, 40, 6, 8, 80⟩,
  ⟨574, 42, 6, 8, 96⟩,
  ⟨574, 512, 8, 8, 48⟩,
  ⟨574, 514, 6, 8, 80⟩,
  ⟨574, 516, 6, 8, 80⟩,
  ⟨574, 520, 6, 8, 80⟩,
  ⟨574, 522, 6, 10, 96⟩,
  ⟨574, 528, 6, 8, 80⟩,
  ⟨574, 530, 6, 10, 96⟩,
  ⟨574, 532, 6, 10, 96⟩,
  ⟨574, 544, 6, 8, 80⟩,
  ⟨574, 546, 6, 8, 96⟩,
  ⟨574, 548, 6, 10, 96⟩,
  ⟨574, 552, 6, 10, 96⟩,
  ⟨574, 554, 6, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange573Keys : erdos1011PriceS10A6L7EdgeRange573Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange573Domain 573 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange573Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange573Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange573 {R J : Nat}
    (hR : 573 ≤ R ∧ R < 575) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange573Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange573Keys erdos1011PriceS10A6L7EdgeRange573Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange573
