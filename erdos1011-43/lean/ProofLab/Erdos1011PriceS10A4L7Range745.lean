import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range745Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range745Table : List Erdos1011PriceWitness := [
  ⟨745, 1, 8, 6, 48⟩,
  ⟨745, 8, 8, 4, 46⟩,
  ⟨745, 9, 6, 6, 74⟩,
  ⟨745, 32, 8, 6, 46⟩,
  ⟨745, 33, 6, 6, 76⟩,
  ⟨745, 40, 6, 6, 76⟩,
  ⟨745, 41, 6, 8, 90⟩,
  ⟨745, 64, 6, 8, 48⟩,
  ⟨745, 72, 6, 8, 74⟩,
  ⟨745, 128, 6, 8, 48⟩,
  ⟨745, 129, 6, 8, 72⟩,
  ⟨745, 136, 6, 8, 74⟩,
  ⟨745, 137, 6, 8, 86⟩,
  ⟨745, 160, 6, 8, 74⟩,
  ⟨745, 161, 6, 8, 86⟩,
  ⟨745, 168, 6, 8, 88⟩,
  ⟨745, 169, 6, 8, 88⟩,
  ⟨745, 192, 6, 8, 70⟩,
  ⟨745, 200, 6, 8, 84⟩,
  ⟨745, 512, 6, 8, 48⟩,
  ⟨745, 513, 6, 8, 72⟩,
  ⟨745, 520, 6, 8, 74⟩,
  ⟨745, 521, 6, 8, 86⟩,
  ⟨745, 544, 6, 8, 74⟩,
  ⟨745, 545, 6, 8, 86⟩,
  ⟨745, 552, 6, 8, 88⟩,
  ⟨745, 553, 6, 8, 88⟩,
  ⟨745, 576, 6, 8, 70⟩,
  ⟨745, 584, 6, 8, 84⟩,
  ⟨745, 640, 6, 8, 70⟩,
  ⟨745, 641, 6, 8, 82⟩,
  ⟨745, 648, 6, 8, 84⟩,
  ⟨745, 649, 6, 8, 84⟩,
  ⟨745, 672, 6, 8, 84⟩,
  ⟨745, 673, 4, 8, 84⟩,
  ⟨745, 680, 6, 8, 86⟩,
  ⟨745, 704, 4, 8, 76⟩,
  ⟨745, 712, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range745Keys : erdos1011PriceS10A4L7Range745Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range745Domain 745 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range745Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range745Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range745 {R J : Nat}
    (hR : 745 ≤ R ∧ R < 746) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range745Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range745Keys erdos1011PriceS10A4L7Range745Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range745
