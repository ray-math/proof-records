import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range703Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range703Table : List Erdos1011PriceWitness := [
  ⟨703, 1, 4, 2, 44⟩,
  ⟨703, 2, 4, 4, 44⟩,
  ⟨703, 4, 4, 4, 44⟩,
  ⟨703, 5, 4, 4, 70⟩,
  ⟨703, 8, 4, 4, 44⟩,
  ⟨703, 9, 4, 4, 70⟩,
  ⟨703, 10, 4, 6, 70⟩,
  ⟨703, 16, 4, 4, 44⟩,
  ⟨703, 17, 4, 4, 70⟩,
  ⟨703, 18, 4, 6, 70⟩,
  ⟨703, 20, 4, 6, 70⟩,
  ⟨703, 21, 4, 6, 90⟩,
  ⟨703, 32, 4, 2, 44⟩,
  ⟨703, 33, 4, 4, 70⟩,
  ⟨703, 34, 4, 4, 70⟩,
  ⟨703, 36, 4, 4, 70⟩,
  ⟨703, 37, 4, 6, 90⟩,
  ⟨703, 40, 4, 4, 70⟩,
  ⟨703, 41, 4, 6, 90⟩,
  ⟨703, 42, 4, 6, 90⟩,
  ⟨703, 128, 4, 4, 44⟩,
  ⟨703, 129, 4, 4, 70⟩,
  ⟨703, 130, 4, 6, 70⟩,
  ⟨703, 132, 4, 6, 70⟩,
  ⟨703, 133, 4, 6, 90⟩,
  ⟨703, 136, 4, 6, 70⟩,
  ⟨703, 137, 4, 6, 90⟩,
  ⟨703, 138, 4, 8, 90⟩,
  ⟨703, 144, 4, 6, 70⟩,
  ⟨703, 145, 4, 6, 90⟩,
  ⟨703, 146, 3, 8, 90⟩,
  ⟨703, 148, 4, 8, 90⟩,
  ⟨703, 149, 3, 8, 102⟩,
  ⟨703, 160, 4, 4, 70⟩,
  ⟨703, 161, 4, 6, 90⟩,
  ⟨703, 162, 4, 6, 90⟩,
  ⟨703, 164, 4, 6, 90⟩,
  ⟨703, 165, 4, 8, 104⟩,
  ⟨703, 168, 4, 6, 90⟩,
  ⟨703, 169, 4, 8, 104⟩,
  ⟨703, 170, 3, 8, 102⟩,
  ⟨703, 512, 4, 4, 44⟩,
  ⟨703, 513, 4, 4, 70⟩,
  ⟨703, 514, 4, 6, 70⟩,
  ⟨703, 516, 4, 6, 70⟩,
  ⟨703, 517, 4, 6, 90⟩,
  ⟨703, 520, 4, 6, 70⟩,
  ⟨703, 521, 4, 6, 90⟩,
  ⟨703, 522, 4, 8, 90⟩,
  ⟨703, 528, 4, 6, 70⟩,
  ⟨703, 529, 4, 6, 90⟩,
  ⟨703, 530, 3, 8, 90⟩,
  ⟨703, 532, 4, 8, 90⟩,
  ⟨703, 533, 3, 8, 102⟩,
  ⟨703, 544, 4, 4, 70⟩,
  ⟨703, 545, 4, 6, 90⟩,
  ⟨703, 546, 4, 6, 90⟩,
  ⟨703, 548, 4, 6, 90⟩,
  ⟨703, 549, 4, 8, 104⟩,
  ⟨703, 552, 4, 6, 90⟩,
  ⟨703, 553, 4, 8, 104⟩,
  ⟨703, 554, 3, 8, 102⟩,
  ⟨703, 640, 4, 6, 70⟩,
  ⟨703, 641, 4, 6, 90⟩,
  ⟨703, 642, 3, 8, 88⟩,
  ⟨703, 644, 3, 8, 90⟩,
  ⟨703, 645, 3, 8, 100⟩,
  ⟨703, 648, 3, 8, 90⟩,
  ⟨703, 649, 3, 8, 100⟩,
  ⟨703, 650, 3, 8, 94⟩,
  ⟨703, 656, 3, 8, 88⟩,
  ⟨703, 657, 3, 8, 98⟩,
  ⟨703, 658, 3, 8, 92⟩,
  ⟨703, 660, 3, 8, 94⟩,
  ⟨703, 672, 4, 6, 90⟩,
  ⟨703, 673, 4, 8, 104⟩,
  ⟨703, 674, 3, 8, 98⟩,
  ⟨703, 676, 3, 8, 100⟩,
  ⟨703, 680, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range703Keys : erdos1011PriceS10A4L7Range703Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range703Domain 703 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range703Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range703Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range703 {R J : Nat}
    (hR : 703 ≤ R ∧ R < 704) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range703Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range703Keys erdos1011PriceS10A4L7Range703Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range703
