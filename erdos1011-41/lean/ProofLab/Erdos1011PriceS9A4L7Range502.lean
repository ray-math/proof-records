import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range502Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range502Table : List Erdos1011PriceWitness := [
  ⟨502, 2, 4, 2, 34⟩,
  ⟨502, 4, 4, 2, 34⟩,
  ⟨502, 16, 4, 2, 34⟩,
  ⟨502, 18, 4, 4, 54⟩,
  ⟨502, 20, 4, 4, 56⟩,
  ⟨502, 32, 4, 4, 34⟩,
  ⟨502, 34, 4, 4, 56⟩,
  ⟨502, 36, 4, 4, 56⟩,
  ⟨502, 64, 4, 2, 34⟩,
  ⟨502, 66, 4, 4, 56⟩,
  ⟨502, 68, 4, 4, 54⟩,
  ⟨502, 80, 4, 4, 54⟩,
  ⟨502, 82, 4, 4, 70⟩,
  ⟨502, 84, 4, 4, 70⟩,
  ⟨502, 128, 4, 4, 34⟩,
  ⟨502, 130, 4, 4, 56⟩,
  ⟨502, 132, 4, 4, 56⟩,
  ⟨502, 144, 4, 4, 56⟩,
  ⟨502, 146, 3, 6, 68⟩,
  ⟨502, 148, 3, 6, 70⟩,
  ⟨502, 160, 3, 6, 53⟩,
  ⟨502, 162, 3, 6, 66⟩,
  ⟨502, 164, 3, 6, 66⟩,
  ⟨502, 192, 4, 4, 56⟩,
  ⟨502, 194, 3, 6, 70⟩,
  ⟨502, 196, 3, 6, 68⟩,
  ⟨502, 208, 3, 6, 68⟩,
  ⟨502, 210, 3, 6, 77⟩,
  ⟨502, 212, 3, 6, 77⟩,
  ⟨502, 256, 4, 4, 34⟩,
  ⟨502, 258, 4, 4, 56⟩,
  ⟨502, 260, 4, 4, 56⟩,
  ⟨502, 272, 4, 4, 56⟩,
  ⟨502, 274, 3, 6, 68⟩,
  ⟨502, 276, 3, 6, 70⟩,
  ⟨502, 288, 3, 6, 53⟩,
  ⟨502, 290, 3, 6, 66⟩,
  ⟨502, 292, 3, 6, 66⟩,
  ⟨502, 320, 4, 4, 56⟩,
  ⟨502, 322, 3, 6, 70⟩,
  ⟨502, 324, 3, 6, 68⟩,
  ⟨502, 336, 3, 6, 68⟩,
  ⟨502, 338, 3, 6, 77⟩,
  ⟨502, 340, 3, 6, 77⟩,
  ⟨502, 384, 3, 6, 53⟩,
  ⟨502, 386, 2, 6, 64⟩,
  ⟨502, 388, 2, 6, 64⟩,
  ⟨502, 400, 2, 6, 66⟩,
  ⟨502, 402, 2, 6, 70⟩,
  ⟨502, 404, 2, 8, 72⟩,
  ⟨502, 416, 2, 8, 60⟩,
  ⟨502, 418, 2, 8, 64⟩,
  ⟨502, 420, 2, 8, 64⟩,
  ⟨502, 448, 2, 6, 66⟩,
  ⟨502, 450, 2, 8, 72⟩,
  ⟨502, 452, 2, 6, 70⟩,
  ⟨502, 464, 2, 6, 72⟩]

theorem erdos1011PriceS9A4L7Range502Keys : erdos1011PriceS9A4L7Range502Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range502Domain 502 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range502Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range502Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range502 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range502Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range502Keys erdos1011PriceS9A4L7Range502Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range502
