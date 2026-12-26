import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range765Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range765Table : List Erdos1011PriceWitness := [
  ⟨765, 1, 4, 2, 44⟩,
  ⟨765, 4, 4, 2, 44⟩,
  ⟨765, 5, 4, 4, 70⟩,
  ⟨765, 8, 4, 4, 44⟩,
  ⟨765, 9, 4, 4, 70⟩,
  ⟨765, 16, 4, 4, 44⟩,
  ⟨765, 17, 4, 4, 70⟩,
  ⟨765, 20, 4, 4, 70⟩,
  ⟨765, 21, 4, 6, 90⟩,
  ⟨765, 32, 4, 4, 44⟩,
  ⟨765, 33, 4, 4, 70⟩,
  ⟨765, 36, 4, 4, 70⟩,
  ⟨765, 37, 4, 6, 90⟩,
  ⟨765, 40, 4, 6, 70⟩,
  ⟨765, 41, 4, 6, 90⟩,
  ⟨765, 64, 4, 4, 44⟩,
  ⟨765, 68, 4, 4, 70⟩,
  ⟨765, 72, 4, 6, 70⟩,
  ⟨765, 80, 4, 6, 70⟩,
  ⟨765, 84, 4, 6, 90⟩,
  ⟨765, 128, 4, 4, 44⟩,
  ⟨765, 129, 4, 4, 70⟩,
  ⟨765, 132, 4, 4, 70⟩,
  ⟨765, 133, 4, 6, 90⟩,
  ⟨765, 136, 4, 6, 70⟩,
  ⟨765, 137, 4, 6, 90⟩,
  ⟨765, 144, 4, 6, 70⟩,
  ⟨765, 145, 4, 6, 90⟩,
  ⟨765, 148, 4, 6, 90⟩,
  ⟨765, 149, 4, 8, 104⟩,
  ⟨765, 160, 4, 6, 70⟩,
  ⟨765, 161, 4, 6, 90⟩,
  ⟨765, 164, 4, 6, 90⟩,
  ⟨765, 165, 4, 8, 104⟩,
  ⟨765, 168, 4, 8, 90⟩,
  ⟨765, 169, 3, 8, 102⟩,
  ⟨765, 192, 4, 6, 70⟩,
  ⟨765, 196, 4, 6, 90⟩,
  ⟨765, 200, 3, 8, 90⟩,
  ⟨765, 208, 4, 8, 90⟩,
  ⟨765, 212, 3, 8, 102⟩,
  ⟨765, 512, 4, 4, 44⟩,
  ⟨765, 513, 4, 4, 70⟩,
  ⟨765, 516, 4, 4, 70⟩,
  ⟨765, 517, 4, 6, 90⟩,
  ⟨765, 520, 4, 6, 70⟩,
  ⟨765, 521, 4, 6, 90⟩,
  ⟨765, 528, 4, 6, 70⟩,
  ⟨765, 529, 4, 6, 90⟩,
  ⟨765, 532, 4, 6, 90⟩,
  ⟨765, 533, 4, 8, 104⟩,
  ⟨765, 544, 4, 6, 70⟩,
  ⟨765, 545, 4, 6, 90⟩,
  ⟨765, 548, 4, 6, 90⟩,
  ⟨765, 549, 4, 8, 104⟩,
  ⟨765, 552, 4, 8, 90⟩,
  ⟨765, 553, 3, 8, 102⟩,
  ⟨765, 576, 4, 6, 70⟩,
  ⟨765, 580, 4, 6, 90⟩,
  ⟨765, 584, 3, 8, 90⟩,
  ⟨765, 592, 4, 8, 90⟩,
  ⟨765, 596, 3, 8, 102⟩,
  ⟨765, 640, 4, 6, 70⟩,
  ⟨765, 641, 4, 6, 90⟩,
  ⟨765, 644, 4, 6, 90⟩,
  ⟨765, 645, 4, 8, 104⟩,
  ⟨765, 648, 3, 8, 88⟩,
  ⟨765, 649, 3, 8, 98⟩,
  ⟨765, 656, 3, 8, 90⟩,
  ⟨765, 657, 3, 8, 100⟩,
  ⟨765, 660, 3, 8, 100⟩,
  ⟨765, 672, 3, 8, 90⟩,
  ⟨765, 673, 3, 8, 100⟩,
  ⟨765, 676, 3, 8, 100⟩,
  ⟨765, 680, 3, 8, 94⟩,
  ⟨765, 704, 3, 8, 88⟩,
  ⟨765, 708, 3, 8, 98⟩,
  ⟨765, 712, 3, 8, 92⟩,
  ⟨765, 720, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range765Keys : erdos1011PriceS10A4L7Range765Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range765Domain 765 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range765Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range765Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range765 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range765Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range765Keys erdos1011PriceS10A4L7Range765Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range765
