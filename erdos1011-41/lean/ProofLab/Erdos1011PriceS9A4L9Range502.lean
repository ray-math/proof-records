import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range502Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range502Table : List Erdos1011PriceWitness := [
  ⟨502, 2, 4, 2, 34⟩,
  ⟨502, 4, 4, 2, 34⟩,
  ⟨502, 16, 4, 2, 34⟩,
  ⟨502, 18, 4, 4, 54⟩,
  ⟨502, 20, 4, 4, 56⟩,
  ⟨502, 32, 4, 4, 34⟩,
  ⟨502, 34, 3, 5, 55⟩,
  ⟨502, 36, 3, 5, 55⟩,
  ⟨502, 64, 4, 4, 34⟩,
  ⟨502, 66, 4, 4, 56⟩,
  ⟨502, 68, 4, 4, 56⟩,
  ⟨502, 80, 4, 4, 56⟩,
  ⟨502, 82, 3, 6, 68⟩,
  ⟨502, 84, 3, 6, 70⟩,
  ⟨502, 128, 4, 4, 34⟩,
  ⟨502, 130, 3, 5, 55⟩,
  ⟨502, 132, 3, 5, 55⟩,
  ⟨502, 144, 3, 5, 55⟩,
  ⟨502, 146, 3, 6, 66⟩,
  ⟨502, 148, 3, 6, 68⟩,
  ⟨502, 160, 3, 6, 53⟩,
  ⟨502, 162, 3, 6, 66⟩,
  ⟨502, 164, 3, 6, 66⟩,
  ⟨502, 256, 4, 2, 34⟩,
  ⟨502, 258, 4, 4, 56⟩,
  ⟨502, 260, 4, 4, 54⟩,
  ⟨502, 272, 4, 4, 54⟩,
  ⟨502, 274, 4, 4, 70⟩,
  ⟨502, 276, 4, 4, 70⟩,
  ⟨502, 288, 3, 5, 55⟩,
  ⟨502, 290, 3, 6, 68⟩,
  ⟨502, 292, 3, 6, 66⟩,
  ⟨502, 320, 4, 4, 56⟩,
  ⟨502, 322, 3, 6, 70⟩,
  ⟨502, 324, 3, 6, 68⟩,
  ⟨502, 336, 3, 6, 68⟩,
  ⟨502, 338, 3, 6, 77⟩,
  ⟨502, 340, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range502Keys : erdos1011PriceS9A4L9Range502Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range502Domain 502 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range502Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range502Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range502 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range502Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range502Keys erdos1011PriceS9A4L9Range502Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range502
