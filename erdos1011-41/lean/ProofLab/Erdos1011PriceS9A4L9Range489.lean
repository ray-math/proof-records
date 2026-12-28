import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range489Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 6, 4, 36⟩,
  ⟨489, 8, 6, 2, 34⟩,
  ⟨489, 9, 4, 4, 54⟩,
  ⟨489, 32, 6, 4, 34⟩,
  ⟨489, 33, 4, 4, 56⟩,
  ⟨489, 40, 4, 4, 56⟩,
  ⟨489, 41, 4, 6, 66⟩,
  ⟨489, 64, 4, 6, 36⟩,
  ⟨489, 65, 4, 6, 54⟩,
  ⟨489, 72, 4, 6, 54⟩,
  ⟨489, 73, 4, 6, 64⟩,
  ⟨489, 128, 4, 6, 36⟩,
  ⟨489, 129, 4, 6, 54⟩,
  ⟨489, 136, 4, 6, 54⟩,
  ⟨489, 137, 4, 6, 64⟩,
  ⟨489, 160, 4, 6, 54⟩,
  ⟨489, 161, 4, 6, 66⟩,
  ⟨489, 168, 4, 6, 66⟩,
  ⟨489, 169, 4, 6, 72⟩,
  ⟨489, 256, 4, 6, 36⟩,
  ⟨489, 264, 4, 6, 54⟩,
  ⟨489, 288, 4, 6, 54⟩,
  ⟨489, 296, 4, 6, 66⟩,
  ⟨489, 320, 4, 6, 54⟩,
  ⟨489, 328, 4, 6, 66⟩,
  ⟨490, 2, 6, 2, 38⟩,
  ⟨490, 8, 6, 2, 38⟩,
  ⟨490, 10, 6, 4, 60⟩,
  ⟨490, 32, 6, 4, 40⟩,
  ⟨490, 34, 6, 4, 62⟩,
  ⟨490, 40, 6, 4, 64⟩,
  ⟨490, 42, 4, 4, 76⟩,
  ⟨490, 64, 6, 6, 40⟩,
  ⟨490, 66, 4, 6, 60⟩,
  ⟨490, 72, 4, 6, 60⟩,
  ⟨490, 74, 4, 6, 70⟩,
  ⟨490, 128, 6, 6, 40⟩,
  ⟨490, 130, 4, 6, 60⟩,
  ⟨490, 136, 4, 6, 60⟩,
  ⟨490, 138, 4, 6, 70⟩,
  ⟨490, 160, 4, 6, 60⟩,
  ⟨490, 162, 4, 6, 70⟩,
  ⟨490, 168, 4, 6, 72⟩,
  ⟨490, 170, 4, 6, 76⟩,
  ⟨490, 256, 6, 4, 40⟩,
  ⟨490, 258, 6, 4, 64⟩,
  ⟨490, 264, 6, 4, 62⟩,
  ⟨490, 266, 4, 4, 76⟩,
  ⟨490, 288, 4, 6, 64⟩,
  ⟨490, 290, 4, 6, 74⟩,
  ⟨490, 296, 4, 6, 74⟩,
  ⟨490, 298, 4, 6, 78⟩,
  ⟨490, 320, 4, 6, 60⟩,
  ⟨490, 322, 4, 6, 72⟩,
  ⟨490, 328, 4, 6, 70⟩,
  ⟨490, 330, 4, 6, 76⟩]

theorem erdos1011PriceS9A4L9Range489Keys : erdos1011PriceS9A4L9Range489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range489Domain 489 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range489Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range489Keys erdos1011PriceS9A4L9Range489Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range489
