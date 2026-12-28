import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range573Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range573Table : List Erdos1011PriceWitness := [
  ⟨573, 1, 6, 4, 40⟩,
  ⟨573, 4, 6, 4, 42⟩,
  ⟨573, 5, 6, 6, 66⟩,
  ⟨573, 8, 6, 6, 42⟩,
  ⟨573, 9, 6, 6, 66⟩,
  ⟨573, 16, 6, 6, 42⟩,
  ⟨573, 17, 6, 6, 66⟩,
  ⟨573, 20, 6, 6, 68⟩,
  ⟨573, 21, 6, 8, 82⟩,
  ⟨573, 32, 6, 6, 42⟩,
  ⟨573, 33, 6, 6, 66⟩,
  ⟨573, 36, 6, 6, 66⟩,
  ⟨573, 37, 6, 6, 80⟩,
  ⟨573, 40, 6, 8, 68⟩,
  ⟨573, 41, 6, 8, 82⟩,
  ⟨573, 512, 6, 6, 42⟩,
  ⟨573, 513, 6, 6, 66⟩,
  ⟨573, 516, 6, 6, 68⟩,
  ⟨573, 517, 6, 8, 82⟩,
  ⟨573, 520, 4, 8, 66⟩,
  ⟨573, 521, 4, 8, 78⟩,
  ⟨573, 528, 4, 8, 66⟩,
  ⟨573, 529, 4, 8, 78⟩,
  ⟨573, 532, 4, 8, 76⟩,
  ⟨573, 533, 4, 8, 80⟩,
  ⟨573, 544, 6, 8, 68⟩,
  ⟨573, 545, 6, 8, 82⟩,
  ⟨573, 548, 6, 8, 82⟩,
  ⟨573, 549, 6, 8, 84⟩,
  ⟨573, 552, 4, 8, 74⟩,
  ⟨573, 553, 4, 8, 78⟩,
  ⟨574, 2, 6, 4, 36⟩,
  ⟨574, 4, 6, 6, 36⟩,
  ⟨574, 8, 6, 6, 36⟩,
  ⟨574, 10, 6, 6, 62⟩,
  ⟨574, 16, 6, 6, 36⟩,
  ⟨574, 18, 6, 6, 62⟩,
  ⟨574, 20, 4, 8, 64⟩,
  ⟨574, 32, 6, 4, 36⟩,
  ⟨574, 34, 6, 6, 60⟩,
  ⟨574, 36, 6, 6, 62⟩,
  ⟨574, 40, 6, 6, 62⟩,
  ⟨574, 42, 4, 8, 78⟩,
  ⟨574, 512, 6, 6, 36⟩,
  ⟨574, 514, 6, 6, 62⟩,
  ⟨574, 516, 4, 8, 64⟩,
  ⟨574, 520, 4, 8, 64⟩,
  ⟨574, 522, 4, 8, 74⟩,
  ⟨574, 528, 4, 8, 64⟩,
  ⟨574, 530, 4, 8, 74⟩,
  ⟨574, 532, 4, 8, 70⟩,
  ⟨574, 544, 6, 6, 62⟩,
  ⟨574, 546, 4, 8, 78⟩,
  ⟨574, 548, 4, 8, 74⟩,
  ⟨574, 552, 4, 8, 74⟩,
  ⟨574, 554, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L9Range573Keys : erdos1011PriceS10A4L9Range573Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range573Domain 573 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range573Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range573Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range573 {R J : Nat}
    (hR : 573 ≤ R ∧ R < 575) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range573Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range573Keys erdos1011PriceS10A4L9Range573Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range573
