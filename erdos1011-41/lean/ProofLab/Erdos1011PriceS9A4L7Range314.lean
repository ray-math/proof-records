import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range314Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range314Table : List Erdos1011PriceWitness := [
  ⟨314, 2, 8, 4, 38⟩,
  ⟨314, 8, 8, 6, 38⟩,
  ⟨314, 10, 6, 6, 60⟩,
  ⟨314, 16, 6, 8, 38⟩,
  ⟨314, 18, 6, 8, 58⟩,
  ⟨314, 32, 6, 6, 40⟩,
  ⟨314, 34, 6, 6, 58⟩,
  ⟨314, 40, 6, 6, 60⟩,
  ⟨314, 42, 6, 8, 68⟩,
  ⟨314, 256, 6, 8, 38⟩,
  ⟨314, 258, 6, 8, 58⟩,
  ⟨314, 264, 6, 8, 58⟩,
  ⟨314, 266, 6, 8, 66⟩,
  ⟨314, 272, 6, 8, 54⟩,
  ⟨314, 274, 4, 8, 62⟩,
  ⟨314, 288, 6, 8, 56⟩,
  ⟨314, 290, 6, 8, 64⟩,
  ⟨314, 296, 6, 8, 64⟩,
  ⟨314, 298, 6, 8, 60⟩,
  ⟨315, 1, 6, 4, 40⟩,
  ⟨315, 2, 6, 4, 40⟩,
  ⟨315, 8, 6, 4, 40⟩,
  ⟨315, 9, 6, 6, 64⟩,
  ⟨315, 10, 6, 6, 66⟩,
  ⟨315, 16, 6, 6, 40⟩,
  ⟨315, 17, 4, 6, 64⟩,
  ⟨315, 18, 4, 6, 64⟩,
  ⟨315, 32, 6, 4, 40⟩,
  ⟨315, 33, 6, 6, 66⟩,
  ⟨315, 34, 6, 6, 64⟩,
  ⟨315, 40, 6, 6, 64⟩,
  ⟨315, 41, 4, 6, 80⟩,
  ⟨315, 42, 4, 6, 80⟩,
  ⟨315, 256, 6, 6, 40⟩,
  ⟨315, 257, 4, 6, 64⟩,
  ⟨315, 258, 4, 6, 64⟩,
  ⟨315, 264, 4, 6, 64⟩,
  ⟨315, 265, 4, 8, 74⟩,
  ⟨315, 266, 4, 8, 74⟩,
  ⟨315, 272, 4, 8, 56⟩,
  ⟨315, 273, 4, 8, 66⟩,
  ⟨315, 274, 4, 8, 66⟩,
  ⟨315, 288, 4, 6, 64⟩,
  ⟨315, 289, 4, 8, 74⟩,
  ⟨315, 290, 4, 8, 74⟩,
  ⟨315, 296, 4, 8, 74⟩,
  ⟨315, 297, 4, 8, 76⟩,
  ⟨315, 298, 4, 8, 76⟩,
  ⟨316, 4, 6, 6, 36⟩,
  ⟨316, 8, 6, 6, 36⟩,
  ⟨316, 16, 6, 6, 36⟩,
  ⟨316, 20, 6, 8, 56⟩,
  ⟨316, 32, 6, 6, 36⟩,
  ⟨316, 36, 6, 6, 56⟩,
  ⟨316, 40, 6, 8, 56⟩,
  ⟨316, 256, 6, 6, 36⟩,
  ⟨316, 260, 6, 8, 56⟩,
  ⟨316, 264, 6, 8, 54⟩,
  ⟨316, 272, 6, 8, 54⟩,
  ⟨316, 276, 6, 8, 62⟩,
  ⟨316, 288, 6, 8, 56⟩,
  ⟨316, 292, 6, 8, 64⟩,
  ⟨316, 296, 6, 8, 62⟩]

theorem erdos1011PriceS9A4L7Range314Keys : erdos1011PriceS9A4L7Range314Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range314Domain 314 3 := by decide +kernel

theorem erdos1011PriceS9A4L7Range314Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range314Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range314 {R J : Nat}
    (hR : 314 ≤ R ∧ R < 317) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range314Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range314Keys erdos1011PriceS9A4L7Range314Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range314
