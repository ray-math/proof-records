import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range330Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range330Table : List Erdos1011PriceWitness := [
  ⟨330, 2, 8, 8, 32⟩,
  ⟨330, 8, 8, 8, 32⟩,
  ⟨330, 10, 8, 8, 48⟩,
  ⟨330, 64, 8, 8, 32⟩,
  ⟨330, 66, 8, 8, 48⟩,
  ⟨330, 72, 6, 8, 48⟩,
  ⟨330, 74, 6, 8, 46⟩,
  ⟨330, 256, 8, 8, 32⟩,
  ⟨330, 258, 8, 8, 48⟩,
  ⟨330, 264, 8, 8, 48⟩,
  ⟨330, 266, 8, 8, 48⟩,
  ⟨330, 320, 8, 8, 48⟩,
  ⟨330, 322, 8, 8, 48⟩,
  ⟨330, 328, 6, 8, 46⟩,
  ⟨330, 330, 0, 8, 32⟩,
  ⟨331, 1, 8, 8, 40⟩,
  ⟨331, 2, 8, 8, 40⟩,
  ⟨331, 8, 8, 6, 40⟩,
  ⟨331, 9, 6, 8, 62⟩,
  ⟨331, 10, 8, 8, 64⟩,
  ⟨331, 64, 8, 6, 40⟩,
  ⟨331, 65, 6, 8, 62⟩,
  ⟨331, 66, 8, 8, 64⟩,
  ⟨331, 72, 8, 6, 64⟩,
  ⟨331, 73, 6, 8, 68⟩,
  ⟨331, 74, 8, 8, 72⟩,
  ⟨331, 256, 8, 8, 40⟩,
  ⟨331, 258, 8, 8, 64⟩,
  ⟨331, 264, 8, 8, 64⟩,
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
  ⟨333, 9, 6, 8, 62⟩,
  ⟨333, 64, 8, 6, 40⟩,
  ⟨333, 65, 8, 8, 64⟩,
  ⟨333, 68, 8, 8, 64⟩,
  ⟨333, 69, 6, 8, 72⟩,
  ⟨333, 72, 6, 8, 64⟩,
  ⟨333, 73, 6, 8, 68⟩,
  ⟨333, 256, 8, 8, 40⟩,
  ⟨333, 260, 8, 8, 64⟩,
  ⟨333, 264, 6, 8, 62⟩,
  ⟨333, 320, 8, 8, 64⟩,
  ⟨333, 324, 6, 8, 72⟩,
  ⟨333, 328, 6, 8, 68⟩]

theorem erdos1011PriceS10A4L9Range330Keys : erdos1011PriceS10A4L9Range330Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range330Domain 330 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range330Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range330Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range330 {R J : Nat}
    (hR : 330 ≤ R ∧ R < 334) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range330Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range330Keys erdos1011PriceS10A4L9Range330Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range330
