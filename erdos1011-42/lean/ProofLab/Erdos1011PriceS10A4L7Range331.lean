import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range331Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range331Table : List Erdos1011PriceWitness := [
  ⟨331, 1, 8, 8, 40⟩,
  ⟨331, 2, 8, 8, 40⟩,
  ⟨331, 8, 8, 6, 40⟩,
  ⟨331, 9, 8, 8, 64⟩,
  ⟨331, 10, 8, 8, 64⟩,
  ⟨331, 64, 8, 8, 40⟩,
  ⟨331, 66, 8, 8, 64⟩,
  ⟨331, 72, 8, 8, 64⟩,
  ⟨331, 74, 8, 8, 72⟩,
  ⟨331, 256, 8, 8, 40⟩,
  ⟨331, 257, 8, 8, 64⟩,
  ⟨331, 258, 8, 8, 64⟩,
  ⟨331, 264, 8, 8, 64⟩,
  ⟨331, 265, 6, 8, 72⟩,
  ⟨331, 266, 8, 8, 72⟩,
  ⟨331, 320, 8, 8, 64⟩,
  ⟨331, 322, 8, 8, 72⟩,
  ⟨331, 328, 8, 8, 72⟩,
  ⟨331, 330, 8, 8, 64⟩,
  ⟨332, 4, 8, 8, 32⟩,
  ⟨332, 8, 8, 8, 32⟩,
  ⟨332, 64, 8, 8, 32⟩,
  ⟨332, 68, 8, 8, 48⟩,
  ⟨332, 72, 8, 8, 48⟩,
  ⟨332, 256, 8, 8, 32⟩,
  ⟨332, 260, 8, 8, 48⟩,
  ⟨332, 264, 8, 8, 48⟩,
  ⟨332, 320, 8, 8, 48⟩,
  ⟨332, 324, 8, 8, 48⟩,
  ⟨332, 328, 8, 8, 48⟩,
  ⟨333, 1, 8, 8, 40⟩,
  ⟨333, 4, 8, 8, 40⟩,
  ⟨333, 5, 8, 8, 64⟩,
  ⟨333, 8, 8, 8, 40⟩,
  ⟨333, 9, 8, 8, 64⟩,
  ⟨333, 64, 8, 8, 40⟩,
  ⟨333, 68, 8, 8, 64⟩,
  ⟨333, 72, 8, 8, 64⟩,
  ⟨333, 256, 8, 8, 40⟩,
  ⟨333, 257, 8, 8, 64⟩,
  ⟨333, 260, 8, 8, 64⟩,
  ⟨333, 261, 8, 8, 72⟩,
  ⟨333, 264, 8, 8, 64⟩,
  ⟨333, 265, 6, 8, 72⟩,
  ⟨333, 320, 8, 8, 64⟩,
  ⟨333, 324, 6, 8, 72⟩,
  ⟨333, 328, 6, 8, 68⟩,
  ⟨334, 2, 8, 8, 40⟩,
  ⟨334, 4, 8, 8, 40⟩,
  ⟨334, 8, 8, 8, 40⟩,
  ⟨334, 10, 8, 8, 64⟩,
  ⟨334, 64, 8, 6, 40⟩,
  ⟨334, 66, 8, 8, 64⟩,
  ⟨334, 68, 8, 8, 64⟩,
  ⟨334, 72, 8, 8, 64⟩,
  ⟨334, 74, 8, 8, 72⟩,
  ⟨334, 256, 8, 8, 40⟩,
  ⟨334, 258, 8, 8, 64⟩,
  ⟨334, 260, 8, 8, 64⟩,
  ⟨334, 264, 8, 8, 64⟩,
  ⟨334, 266, 8, 8, 72⟩,
  ⟨334, 320, 8, 8, 64⟩,
  ⟨334, 322, 8, 8, 72⟩,
  ⟨334, 324, 6, 8, 72⟩,
  ⟨334, 328, 8, 8, 72⟩,
  ⟨334, 330, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range331Keys : erdos1011PriceS10A4L7Range331Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range331Domain 331 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range331Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range331Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range331 {R J : Nat}
    (hR : 331 ≤ R ∧ R < 335) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range331Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range331Keys erdos1011PriceS10A4L7Range331Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range331
