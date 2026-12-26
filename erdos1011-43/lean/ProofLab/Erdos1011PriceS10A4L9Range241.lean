import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range241Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 8, 6, 38⟩,
  ⟨241, 16, 8, 8, 40⟩,
  ⟨241, 17, 8, 8, 64⟩,
  ⟨241, 32, 8, 8, 40⟩,
  ⟨241, 33, 8, 8, 64⟩,
  ⟨241, 64, 8, 8, 40⟩,
  ⟨241, 65, 8, 8, 64⟩,
  ⟨241, 80, 6, 8, 64⟩,
  ⟨241, 81, 6, 8, 72⟩,
  ⟨241, 128, 8, 6, 40⟩,
  ⟨241, 129, 8, 8, 64⟩,
  ⟨241, 144, 8, 8, 64⟩,
  ⟨241, 145, 8, 8, 72⟩,
  ⟨241, 160, 8, 8, 64⟩,
  ⟨241, 161, 8, 8, 72⟩,
  ⟨242, 2, 8, 6, 40⟩,
  ⟨242, 16, 8, 8, 40⟩,
  ⟨242, 18, 8, 8, 64⟩,
  ⟨242, 32, 8, 8, 40⟩,
  ⟨242, 34, 8, 8, 64⟩,
  ⟨242, 64, 8, 8, 40⟩,
  ⟨242, 66, 8, 8, 64⟩,
  ⟨242, 80, 8, 8, 64⟩,
  ⟨242, 82, 6, 8, 72⟩,
  ⟨242, 128, 8, 8, 40⟩,
  ⟨242, 130, 8, 8, 64⟩,
  ⟨242, 144, 8, 8, 64⟩,
  ⟨242, 146, 8, 8, 72⟩,
  ⟨242, 160, 8, 8, 64⟩,
  ⟨242, 162, 6, 8, 72⟩,
  ⟨243, 1, 8, 6, 46⟩,
  ⟨243, 2, 6, 6, 48⟩,
  ⟨243, 16, 6, 6, 48⟩,
  ⟨243, 17, 6, 6, 74⟩,
  ⟨243, 18, 6, 8, 72⟩,
  ⟨243, 32, 6, 8, 46⟩,
  ⟨243, 33, 6, 8, 72⟩,
  ⟨243, 34, 6, 8, 70⟩,
  ⟨243, 64, 6, 8, 46⟩,
  ⟨243, 65, 6, 8, 72⟩,
  ⟨243, 66, 6, 8, 70⟩,
  ⟨243, 80, 6, 8, 70⟩,
  ⟨243, 81, 6, 8, 84⟩,
  ⟨243, 82, 6, 8, 82⟩,
  ⟨243, 128, 8, 6, 46⟩,
  ⟨243, 129, 6, 6, 76⟩,
  ⟨243, 130, 6, 6, 74⟩,
  ⟨243, 144, 6, 6, 74⟩,
  ⟨243, 145, 6, 8, 88⟩,
  ⟨243, 146, 6, 8, 86⟩,
  ⟨243, 160, 6, 8, 72⟩,
  ⟨243, 161, 6, 8, 86⟩,
  ⟨243, 162, 6, 8, 84⟩,
  ⟨244, 4, 8, 6, 38⟩,
  ⟨244, 16, 8, 6, 40⟩,
  ⟨244, 20, 8, 8, 64⟩,
  ⟨244, 32, 8, 8, 40⟩,
  ⟨244, 36, 8, 8, 64⟩,
  ⟨244, 64, 8, 8, 40⟩,
  ⟨244, 68, 8, 8, 64⟩,
  ⟨244, 80, 8, 8, 64⟩,
  ⟨244, 84, 8, 8, 72⟩,
  ⟨244, 128, 8, 8, 40⟩,
  ⟨244, 132, 8, 8, 64⟩,
  ⟨244, 144, 8, 8, 64⟩,
  ⟨244, 148, 8, 8, 72⟩,
  ⟨244, 160, 6, 8, 64⟩,
  ⟨244, 164, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L9Range241Keys : erdos1011PriceS10A4L9Range241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range241Domain 241 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range241Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range241Keys erdos1011PriceS10A4L9Range241Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range241
