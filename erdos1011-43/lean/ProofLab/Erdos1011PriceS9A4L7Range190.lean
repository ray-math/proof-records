import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range190Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range190Table : List Erdos1011PriceWitness := [
  ⟨190, 2, 6, 4, 36⟩,
  ⟨190, 4, 6, 6, 36⟩,
  ⟨190, 8, 6, 6, 36⟩,
  ⟨190, 10, 4, 6, 60⟩,
  ⟨190, 16, 6, 6, 36⟩,
  ⟨190, 18, 4, 6, 60⟩,
  ⟨190, 20, 4, 6, 60⟩,
  ⟨190, 32, 6, 4, 36⟩,
  ⟨190, 34, 4, 6, 60⟩,
  ⟨190, 36, 4, 6, 60⟩,
  ⟨190, 40, 4, 6, 60⟩,
  ⟨190, 42, 4, 6, 72⟩,
  ⟨190, 128, 6, 6, 36⟩,
  ⟨190, 130, 4, 6, 60⟩,
  ⟨190, 132, 4, 6, 60⟩,
  ⟨190, 136, 4, 6, 60⟩,
  ⟨190, 138, 4, 8, 70⟩,
  ⟨190, 144, 4, 6, 60⟩,
  ⟨190, 146, 4, 8, 70⟩,
  ⟨190, 148, 4, 8, 68⟩,
  ⟨190, 160, 4, 6, 60⟩,
  ⟨190, 162, 4, 6, 72⟩,
  ⟨190, 164, 4, 8, 70⟩,
  ⟨190, 168, 4, 8, 70⟩,
  ⟨190, 170, 4, 8, 72⟩,
  ⟨191, 1, 4, 2, 38⟩,
  ⟨191, 2, 4, 4, 38⟩,
  ⟨191, 4, 4, 4, 38⟩,
  ⟨191, 5, 4, 4, 60⟩,
  ⟨191, 8, 4, 4, 38⟩,
  ⟨191, 9, 4, 4, 60⟩,
  ⟨191, 10, 4, 6, 60⟩,
  ⟨191, 16, 4, 4, 38⟩,
  ⟨191, 17, 4, 4, 60⟩,
  ⟨191, 18, 4, 6, 60⟩,
  ⟨191, 20, 4, 6, 60⟩,
  ⟨191, 21, 4, 6, 76⟩,
  ⟨191, 32, 4, 2, 38⟩,
  ⟨191, 33, 4, 4, 60⟩,
  ⟨191, 34, 4, 4, 60⟩,
  ⟨191, 36, 4, 4, 60⟩,
  ⟨191, 37, 4, 6, 76⟩,
  ⟨191, 40, 4, 4, 60⟩,
  ⟨191, 41, 4, 6, 76⟩,
  ⟨191, 42, 4, 6, 76⟩,
  ⟨191, 128, 4, 4, 38⟩,
  ⟨191, 129, 4, 4, 60⟩,
  ⟨191, 130, 4, 6, 60⟩,
  ⟨191, 132, 4, 6, 60⟩,
  ⟨191, 133, 4, 6, 76⟩,
  ⟨191, 136, 4, 6, 60⟩,
  ⟨191, 137, 4, 6, 76⟩,
  ⟨191, 138, 3, 8, 74⟩,
  ⟨191, 144, 4, 6, 60⟩,
  ⟨191, 145, 3, 6, 76⟩,
  ⟨191, 146, 3, 8, 72⟩,
  ⟨191, 148, 3, 8, 74⟩,
  ⟨191, 149, 3, 8, 81⟩,
  ⟨191, 160, 4, 4, 60⟩,
  ⟨191, 161, 4, 6, 76⟩,
  ⟨191, 162, 3, 6, 76⟩,
  ⟨191, 164, 4, 6, 76⟩,
  ⟨191, 165, 4, 8, 86⟩,
  ⟨191, 168, 4, 6, 76⟩,
  ⟨191, 169, 4, 8, 86⟩,
  ⟨191, 170, 3, 8, 81⟩,
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨192, 192, 0, 8, 16⟩,
  ⟨193, 1, 8, 8, 24⟩,
  ⟨193, 64, 8, 8, 24⟩,
  ⟨193, 128, 8, 8, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨193, 192, 8, 8, 32⟩]

theorem erdos1011PriceS9A4L7Range190Keys : erdos1011PriceS9A4L7Range190Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range190Domain 190 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range190Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range190Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range190 {R J : Nat}
    (hR : 190 ≤ R ∧ R < 194) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range190Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range190Keys erdos1011PriceS9A4L7Range190Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range190
