import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range355Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range355Table : List Erdos1011PriceWitness := [
  ⟨355, 1, 8, 8, 40⟩,
  ⟨355, 2, 8, 8, 40⟩,
  ⟨355, 32, 8, 8, 40⟩,
  ⟨355, 33, 8, 8, 64⟩,
  ⟨355, 34, 8, 8, 64⟩,
  ⟨355, 64, 8, 8, 40⟩,
  ⟨355, 66, 8, 8, 64⟩,
  ⟨355, 256, 8, 8, 40⟩,
  ⟨355, 257, 8, 8, 64⟩,
  ⟨355, 258, 8, 8, 64⟩,
  ⟨355, 288, 8, 8, 64⟩,
  ⟨355, 289, 8, 8, 72⟩,
  ⟨355, 290, 8, 8, 72⟩,
  ⟨355, 320, 8, 8, 64⟩,
  ⟨355, 322, 8, 8, 72⟩,
  ⟨356, 4, 8, 8, 32⟩,
  ⟨356, 32, 8, 8, 32⟩,
  ⟨356, 36, 8, 8, 48⟩,
  ⟨356, 64, 8, 8, 32⟩,
  ⟨356, 68, 8, 8, 48⟩,
  ⟨356, 256, 8, 8, 32⟩,
  ⟨356, 260, 8, 8, 48⟩,
  ⟨356, 288, 8, 8, 48⟩,
  ⟨356, 292, 8, 8, 48⟩,
  ⟨356, 320, 8, 8, 48⟩,
  ⟨356, 324, 8, 8, 48⟩,
  ⟨357, 1, 8, 8, 40⟩,
  ⟨357, 4, 8, 6, 40⟩,
  ⟨357, 5, 8, 8, 64⟩,
  ⟨357, 32, 8, 8, 40⟩,
  ⟨357, 33, 8, 8, 64⟩,
  ⟨357, 36, 8, 8, 64⟩,
  ⟨357, 37, 8, 8, 72⟩,
  ⟨357, 64, 8, 8, 40⟩,
  ⟨357, 68, 8, 8, 64⟩,
  ⟨357, 256, 8, 8, 40⟩,
  ⟨357, 257, 8, 8, 64⟩,
  ⟨357, 260, 8, 8, 64⟩,
  ⟨357, 261, 8, 8, 72⟩,
  ⟨357, 288, 8, 8, 64⟩,
  ⟨357, 289, 8, 8, 72⟩,
  ⟨357, 292, 8, 8, 72⟩,
  ⟨357, 293, 8, 8, 64⟩,
  ⟨357, 320, 8, 8, 64⟩,
  ⟨357, 324, 6, 8, 72⟩,
  ⟨358, 2, 8, 8, 40⟩,
  ⟨358, 4, 8, 8, 40⟩,
  ⟨358, 32, 8, 8, 40⟩,
  ⟨358, 34, 8, 8, 64⟩,
  ⟨358, 36, 8, 8, 64⟩,
  ⟨358, 64, 8, 8, 40⟩,
  ⟨358, 66, 8, 8, 64⟩,
  ⟨358, 68, 8, 8, 64⟩,
  ⟨358, 256, 8, 8, 40⟩,
  ⟨358, 258, 8, 8, 64⟩,
  ⟨358, 260, 8, 8, 64⟩,
  ⟨358, 288, 8, 8, 64⟩,
  ⟨358, 290, 6, 8, 72⟩,
  ⟨358, 292, 6, 8, 68⟩,
  ⟨358, 320, 8, 8, 64⟩,
  ⟨358, 322, 8, 8, 72⟩,
  ⟨358, 324, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range355Keys : erdos1011PriceS10A4L7Range355Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range355Domain 355 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range355Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range355Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range355 {R J : Nat}
    (hR : 355 ≤ R ∧ R < 359) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range355Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range355Keys erdos1011PriceS10A4L7Range355Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range355
