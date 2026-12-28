import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range243Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range243Table : List Erdos1011PriceWitness := [
  ⟨243, 1, 8, 8, 48⟩,
  ⟨243, 2, 8, 6, 48⟩,
  ⟨243, 16, 8, 6, 48⟩,
  ⟨243, 18, 6, 8, 80⟩,
  ⟨243, 32, 8, 8, 48⟩,
  ⟨243, 33, 6, 8, 76⟩,
  ⟨243, 34, 6, 8, 78⟩,
  ⟨243, 48, 6, 8, 78⟩,
  ⟨243, 50, 6, 8, 90⟩,
  ⟨243, 64, 8, 8, 48⟩,
  ⟨243, 65, 6, 8, 76⟩,
  ⟨243, 66, 6, 8, 78⟩,
  ⟨243, 80, 6, 8, 78⟩,
  ⟨243, 82, 6, 8, 90⟩,
  ⟨243, 96, 6, 8, 76⟩,
  ⟨243, 97, 6, 8, 86⟩,
  ⟨243, 98, 6, 8, 88⟩,
  ⟨243, 112, 6, 8, 88⟩,
  ⟨243, 114, 6, 8, 88⟩,
  ⟨243, 128, 8, 8, 48⟩,
  ⟨243, 129, 6, 8, 76⟩,
  ⟨243, 130, 6, 8, 78⟩,
  ⟨243, 144, 6, 8, 78⟩,
  ⟨243, 146, 6, 8, 90⟩,
  ⟨243, 160, 6, 8, 76⟩,
  ⟨243, 161, 6, 8, 86⟩,
  ⟨243, 162, 6, 8, 88⟩,
  ⟨243, 176, 6, 8, 88⟩,
  ⟨243, 178, 6, 8, 88⟩,
  ⟨243, 192, 6, 8, 76⟩,
  ⟨243, 193, 6, 8, 86⟩,
  ⟨243, 194, 6, 8, 88⟩,
  ⟨243, 208, 6, 8, 88⟩,
  ⟨243, 210, 6, 8, 88⟩,
  ⟨243, 224, 6, 8, 86⟩,
  ⟨243, 225, 4, 8, 84⟩,
  ⟨243, 226, 6, 8, 86⟩,
  ⟨243, 240, 6, 8, 86⟩,
  ⟨244, 4, 8, 6, 40⟩,
  ⟨244, 16, 8, 6, 40⟩,
  ⟨244, 20, 8, 8, 64⟩,
  ⟨244, 32, 8, 8, 40⟩,
  ⟨244, 36, 8, 8, 64⟩,
  ⟨244, 48, 8, 8, 64⟩,
  ⟨244, 52, 8, 8, 72⟩,
  ⟨244, 64, 8, 8, 40⟩,
  ⟨244, 68, 8, 8, 64⟩,
  ⟨244, 80, 8, 8, 64⟩,
  ⟨244, 84, 8, 8, 72⟩,
  ⟨244, 96, 8, 8, 64⟩,
  ⟨244, 100, 8, 8, 72⟩,
  ⟨244, 112, 8, 8, 72⟩,
  ⟨244, 116, 8, 8, 64⟩,
  ⟨244, 128, 8, 8, 40⟩,
  ⟨244, 132, 8, 8, 64⟩,
  ⟨244, 144, 8, 8, 64⟩,
  ⟨244, 148, 8, 8, 72⟩,
  ⟨244, 160, 8, 8, 64⟩,
  ⟨244, 164, 8, 8, 72⟩,
  ⟨244, 176, 8, 8, 72⟩,
  ⟨244, 180, 8, 8, 64⟩,
  ⟨244, 192, 8, 8, 64⟩,
  ⟨244, 196, 8, 8, 72⟩,
  ⟨244, 208, 8, 8, 72⟩,
  ⟨244, 212, 8, 8, 64⟩,
  ⟨244, 224, 6, 8, 64⟩,
  ⟨244, 228, 4, 8, 58⟩,
  ⟨244, 240, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range243Keys : erdos1011PriceS10A4L5Range243Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range243Domain 243 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range243Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range243Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range243 {R J : Nat}
    (hR : 243 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range243Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range243Keys erdos1011PriceS10A4L5Range243Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range243
