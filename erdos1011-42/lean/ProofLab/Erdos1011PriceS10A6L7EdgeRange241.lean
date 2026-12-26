import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange241Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 8, 8, 46⟩,
  ⟨241, 16, 8, 8, 46⟩,
  ⟨241, 17, 8, 8, 72⟩,
  ⟨241, 32, 8, 8, 46⟩,
  ⟨241, 33, 8, 10, 72⟩,
  ⟨241, 64, 8, 8, 46⟩,
  ⟨241, 80, 8, 10, 72⟩,
  ⟨241, 128, 8, 8, 46⟩,
  ⟨241, 129, 8, 10, 72⟩,
  ⟨241, 144, 8, 10, 72⟩,
  ⟨241, 145, 8, 10, 84⟩,
  ⟨241, 160, 8, 10, 72⟩,
  ⟨241, 161, 8, 10, 86⟩,
  ⟨241, 192, 8, 10, 72⟩,
  ⟨241, 208, 8, 10, 86⟩,
  ⟨242, 2, 10, 6, 48⟩,
  ⟨242, 16, 8, 8, 50⟩,
  ⟨242, 18, 8, 8, 74⟩,
  ⟨242, 32, 8, 10, 48⟩,
  ⟨242, 34, 8, 10, 74⟩,
  ⟨242, 64, 10, 8, 48⟩,
  ⟨242, 66, 8, 8, 76⟩,
  ⟨242, 80, 8, 8, 76⟩,
  ⟨242, 82, 8, 10, 86⟩,
  ⟨242, 128, 8, 10, 48⟩,
  ⟨242, 130, 8, 10, 74⟩,
  ⟨242, 144, 8, 10, 74⟩,
  ⟨242, 146, 8, 10, 84⟩,
  ⟨242, 160, 8, 10, 74⟩,
  ⟨242, 162, 8, 10, 86⟩,
  ⟨242, 192, 8, 10, 74⟩,
  ⟨242, 194, 8, 10, 86⟩,
  ⟨242, 208, 8, 10, 86⟩,
  ⟨242, 210, 8, 10, 84⟩,
  ⟨243, 1, 8, 8, 48⟩,
  ⟨243, 2, 8, 6, 48⟩,
  ⟨243, 16, 8, 6, 48⟩,
  ⟨243, 17, 6, 8, 80⟩,
  ⟨243, 18, 6, 8, 80⟩,
  ⟨243, 32, 8, 8, 48⟩,
  ⟨243, 33, 6, 8, 80⟩,
  ⟨243, 34, 6, 8, 80⟩,
  ⟨243, 64, 8, 8, 48⟩,
  ⟨243, 66, 6, 8, 80⟩,
  ⟨243, 80, 6, 8, 80⟩,
  ⟨243, 82, 6, 8, 96⟩,
  ⟨243, 128, 8, 8, 48⟩,
  ⟨243, 129, 6, 8, 80⟩,
  ⟨243, 130, 6, 8, 80⟩,
  ⟨243, 144, 6, 8, 80⟩,
  ⟨243, 145, 6, 10, 96⟩,
  ⟨243, 146, 6, 8, 96⟩,
  ⟨243, 160, 6, 8, 80⟩,
  ⟨243, 161, 6, 10, 96⟩,
  ⟨243, 162, 6, 10, 96⟩,
  ⟨243, 192, 6, 8, 80⟩,
  ⟨243, 194, 6, 10, 96⟩,
  ⟨243, 208, 6, 10, 96⟩,
  ⟨243, 210, 6, 10, 102⟩,
  ⟨244, 4, 10, 6, 48⟩,
  ⟨244, 16, 10, 8, 48⟩,
  ⟨244, 20, 8, 8, 76⟩,
  ⟨244, 32, 8, 10, 48⟩,
  ⟨244, 36, 8, 10, 74⟩,
  ⟨244, 64, 8, 8, 50⟩,
  ⟨244, 68, 8, 8, 74⟩,
  ⟨244, 80, 8, 8, 76⟩,
  ⟨244, 84, 8, 10, 86⟩,
  ⟨244, 128, 8, 10, 48⟩,
  ⟨244, 132, 8, 10, 74⟩,
  ⟨244, 144, 8, 10, 74⟩,
  ⟨244, 148, 8, 10, 86⟩,
  ⟨244, 160, 8, 10, 74⟩,
  ⟨244, 164, 8, 10, 86⟩,
  ⟨244, 192, 8, 10, 74⟩,
  ⟨244, 196, 8, 10, 84⟩,
  ⟨244, 208, 8, 10, 86⟩,
  ⟨244, 212, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange241Keys : erdos1011PriceS10A6L7EdgeRange241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange241Domain 241 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange241Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange241Keys erdos1011PriceS10A6L7EdgeRange241Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange241
