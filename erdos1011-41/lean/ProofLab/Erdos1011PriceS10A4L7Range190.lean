import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range190Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range190Table : List Erdos1011PriceWitness := [
  ⟨190, 2, 8, 6, 48⟩,
  ⟨190, 4, 8, 8, 48⟩,
  ⟨190, 8, 8, 8, 48⟩,
  ⟨190, 10, 6, 8, 78⟩,
  ⟨190, 16, 8, 8, 48⟩,
  ⟨190, 18, 6, 8, 78⟩,
  ⟨190, 20, 6, 8, 76⟩,
  ⟨190, 32, 8, 6, 48⟩,
  ⟨190, 34, 6, 8, 80⟩,
  ⟨190, 36, 6, 8, 78⟩,
  ⟨190, 40, 6, 8, 78⟩,
  ⟨190, 42, 6, 8, 90⟩,
  ⟨190, 128, 8, 8, 48⟩,
  ⟨190, 130, 6, 8, 78⟩,
  ⟨190, 132, 6, 8, 76⟩,
  ⟨190, 136, 6, 8, 76⟩,
  ⟨190, 138, 6, 8, 88⟩,
  ⟨190, 144, 6, 8, 76⟩,
  ⟨190, 146, 6, 8, 88⟩,
  ⟨190, 148, 6, 8, 86⟩,
  ⟨190, 160, 6, 8, 78⟩,
  ⟨190, 162, 6, 8, 90⟩,
  ⟨190, 164, 6, 8, 88⟩,
  ⟨190, 168, 6, 8, 88⟩,
  ⟨190, 170, 6, 8, 88⟩,
  ⟨191, 1, 6, 4, 52⟩,
  ⟨191, 2, 6, 6, 52⟩,
  ⟨191, 4, 6, 6, 52⟩,
  ⟨191, 5, 6, 6, 84⟩,
  ⟨191, 8, 6, 6, 52⟩,
  ⟨191, 9, 6, 6, 84⟩,
  ⟨191, 10, 6, 8, 82⟩,
  ⟨191, 16, 6, 6, 52⟩,
  ⟨191, 17, 6, 6, 84⟩,
  ⟨191, 18, 6, 8, 82⟩,
  ⟨191, 20, 6, 8, 82⟩,
  ⟨191, 21, 6, 8, 102⟩,
  ⟨191, 32, 6, 4, 52⟩,
  ⟨191, 33, 6, 6, 84⟩,
  ⟨191, 34, 6, 6, 84⟩,
  ⟨191, 36, 6, 6, 84⟩,
  ⟨191, 37, 6, 8, 104⟩,
  ⟨191, 40, 6, 6, 84⟩,
  ⟨191, 41, 6, 8, 104⟩,
  ⟨191, 42, 6, 8, 102⟩,
  ⟨191, 128, 6, 6, 52⟩,
  ⟨191, 129, 6, 6, 84⟩,
  ⟨191, 130, 6, 8, 82⟩,
  ⟨191, 132, 6, 8, 82⟩,
  ⟨191, 133, 6, 8, 102⟩,
  ⟨191, 136, 6, 8, 82⟩,
  ⟨191, 137, 6, 8, 102⟩,
  ⟨191, 138, 4, 8, 96⟩,
  ⟨191, 144, 6, 8, 82⟩,
  ⟨191, 145, 6, 8, 102⟩,
  ⟨191, 146, 4, 8, 96⟩,
  ⟨191, 148, 4, 8, 96⟩,
  ⟨191, 149, 4, 8, 102⟩,
  ⟨191, 160, 6, 6, 84⟩,
  ⟨191, 161, 6, 8, 104⟩,
  ⟨191, 162, 6, 8, 102⟩,
  ⟨191, 164, 6, 8, 102⟩,
  ⟨191, 165, 4, 8, 110⟩,
  ⟨191, 168, 6, 8, 102⟩,
  ⟨191, 169, 4, 8, 110⟩,
  ⟨191, 170, 4, 8, 102⟩,
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨192, 192, 0, 8, 16⟩,
  ⟨193, 1, 8, 8, 24⟩,
  ⟨193, 64, 8, 8, 24⟩,
  ⟨193, 128, 8, 8, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨193, 192, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range190Keys : erdos1011PriceS10A4L7Range190Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range190Domain 190 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range190Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range190Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range190 {R J : Nat}
    (hR : 190 ≤ R ∧ R < 194) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range190Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range190Keys erdos1011PriceS10A4L7Range190Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range190
