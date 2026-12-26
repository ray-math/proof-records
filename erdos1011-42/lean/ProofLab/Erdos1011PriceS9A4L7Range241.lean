import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range241Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 6, 6, 36⟩,
  ⟨241, 16, 6, 6, 36⟩,
  ⟨241, 17, 6, 6, 56⟩,
  ⟨241, 32, 6, 6, 36⟩,
  ⟨241, 33, 6, 8, 56⟩,
  ⟨241, 64, 6, 6, 36⟩,
  ⟨241, 80, 6, 8, 56⟩,
  ⟨241, 128, 6, 6, 36⟩,
  ⟨241, 129, 6, 8, 56⟩,
  ⟨241, 144, 6, 8, 56⟩,
  ⟨241, 145, 6, 8, 64⟩,
  ⟨241, 160, 6, 8, 54⟩,
  ⟨241, 161, 6, 8, 62⟩,
  ⟨241, 192, 6, 8, 54⟩,
  ⟨241, 208, 6, 8, 62⟩,
  ⟨242, 2, 8, 4, 38⟩,
  ⟨242, 16, 6, 6, 40⟩,
  ⟨242, 18, 6, 6, 58⟩,
  ⟨242, 32, 6, 8, 38⟩,
  ⟨242, 34, 6, 8, 58⟩,
  ⟨242, 64, 8, 6, 38⟩,
  ⟨242, 66, 6, 6, 60⟩,
  ⟨242, 80, 6, 6, 60⟩,
  ⟨242, 82, 6, 8, 68⟩,
  ⟨242, 128, 6, 8, 38⟩,
  ⟨242, 130, 6, 8, 58⟩,
  ⟨242, 144, 6, 8, 56⟩,
  ⟨242, 146, 6, 8, 64⟩,
  ⟨242, 160, 6, 8, 54⟩,
  ⟨242, 162, 4, 8, 62⟩,
  ⟨242, 192, 6, 8, 58⟩,
  ⟨242, 194, 6, 8, 66⟩,
  ⟨242, 208, 6, 8, 64⟩,
  ⟨242, 210, 6, 8, 60⟩,
  ⟨243, 1, 6, 6, 36⟩,
  ⟨243, 2, 6, 4, 36⟩,
  ⟨243, 16, 6, 4, 36⟩,
  ⟨243, 17, 4, 6, 60⟩,
  ⟨243, 18, 4, 6, 60⟩,
  ⟨243, 32, 6, 6, 36⟩,
  ⟨243, 33, 4, 6, 60⟩,
  ⟨243, 34, 4, 6, 60⟩,
  ⟨243, 64, 6, 6, 36⟩,
  ⟨243, 66, 4, 6, 60⟩,
  ⟨243, 80, 4, 6, 60⟩,
  ⟨243, 82, 4, 6, 72⟩,
  ⟨243, 128, 6, 6, 36⟩,
  ⟨243, 129, 4, 6, 60⟩,
  ⟨243, 130, 4, 6, 60⟩,
  ⟨243, 144, 4, 6, 60⟩,
  ⟨243, 145, 4, 8, 70⟩,
  ⟨243, 146, 4, 6, 72⟩,
  ⟨243, 160, 4, 6, 60⟩,
  ⟨243, 161, 4, 8, 68⟩,
  ⟨243, 162, 4, 8, 70⟩,
  ⟨243, 192, 4, 6, 60⟩,
  ⟨243, 194, 4, 8, 70⟩,
  ⟨243, 208, 4, 8, 70⟩,
  ⟨243, 210, 4, 8, 72⟩,
  ⟨244, 4, 8, 4, 38⟩,
  ⟨244, 16, 8, 6, 38⟩,
  ⟨244, 20, 6, 6, 60⟩,
  ⟨244, 32, 6, 8, 38⟩,
  ⟨244, 36, 6, 8, 58⟩,
  ⟨244, 64, 6, 6, 40⟩,
  ⟨244, 68, 6, 6, 58⟩,
  ⟨244, 80, 6, 6, 60⟩,
  ⟨244, 84, 6, 8, 68⟩,
  ⟨244, 128, 6, 8, 38⟩,
  ⟨244, 132, 6, 8, 58⟩,
  ⟨244, 144, 6, 8, 58⟩,
  ⟨244, 148, 6, 8, 66⟩,
  ⟨244, 160, 6, 8, 54⟩,
  ⟨244, 164, 4, 8, 62⟩,
  ⟨244, 192, 6, 8, 56⟩,
  ⟨244, 196, 6, 8, 64⟩,
  ⟨244, 208, 6, 8, 64⟩,
  ⟨244, 212, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L7Range241Keys : erdos1011PriceS9A4L7Range241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range241Domain 241 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range241Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range241Keys erdos1011PriceS9A4L7Range241Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range241
