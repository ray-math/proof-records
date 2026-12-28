import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range243Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range243Table : List Erdos1011PriceWitness := [
  ⟨243, 1, 8, 8, 48⟩,
  ⟨243, 2, 8, 6, 48⟩,
  ⟨243, 16, 8, 6, 48⟩,
  ⟨243, 18, 6, 8, 80⟩,
  ⟨243, 32, 8, 8, 48⟩,
  ⟨243, 33, 6, 8, 80⟩,
  ⟨243, 34, 6, 8, 80⟩,
  ⟨243, 48, 6, 8, 80⟩,
  ⟨243, 50, 6, 8, 96⟩,
  ⟨243, 64, 8, 8, 48⟩,
  ⟨243, 65, 6, 8, 80⟩,
  ⟨243, 66, 6, 8, 80⟩,
  ⟨243, 80, 6, 8, 80⟩,
  ⟨243, 82, 6, 8, 96⟩,
  ⟨243, 96, 6, 8, 80⟩,
  ⟨243, 97, 6, 10, 92⟩,
  ⟨243, 98, 6, 10, 94⟩,
  ⟨243, 112, 6, 10, 94⟩,
  ⟨243, 114, 6, 10, 96⟩,
  ⟨243, 128, 8, 8, 48⟩,
  ⟨243, 129, 6, 8, 80⟩,
  ⟨243, 130, 6, 8, 80⟩,
  ⟨243, 144, 6, 8, 80⟩,
  ⟨243, 146, 6, 8, 96⟩,
  ⟨243, 160, 6, 8, 80⟩,
  ⟨243, 161, 6, 10, 92⟩,
  ⟨243, 162, 6, 10, 94⟩,
  ⟨243, 176, 6, 10, 94⟩,
  ⟨243, 178, 6, 10, 96⟩,
  ⟨243, 192, 6, 8, 80⟩,
  ⟨243, 193, 6, 10, 92⟩,
  ⟨243, 194, 6, 10, 94⟩,
  ⟨243, 208, 6, 10, 94⟩,
  ⟨243, 210, 6, 10, 96⟩,
  ⟨243, 224, 6, 10, 92⟩,
  ⟨243, 225, 4, 10, 92⟩,
  ⟨243, 226, 6, 10, 94⟩,
  ⟨243, 240, 6, 10, 94⟩,
  ⟨243, 242, 6, 10, 84⟩,
  ⟨244, 4, 10, 6, 48⟩,
  ⟨244, 16, 10, 6, 48⟩,
  ⟨244, 20, 8, 8, 76⟩,
  ⟨244, 32, 8, 10, 50⟩,
  ⟨244, 36, 8, 10, 76⟩,
  ⟨244, 48, 8, 10, 76⟩,
  ⟨244, 52, 8, 10, 86⟩,
  ⟨244, 64, 8, 10, 50⟩,
  ⟨244, 68, 8, 10, 76⟩,
  ⟨244, 80, 8, 10, 76⟩,
  ⟨244, 84, 8, 10, 86⟩,
  ⟨244, 96, 8, 10, 72⟩,
  ⟨244, 100, 8, 10, 82⟩,
  ⟨244, 112, 8, 10, 82⟩,
  ⟨244, 116, 8, 10, 76⟩,
  ⟨244, 128, 8, 10, 50⟩,
  ⟨244, 132, 8, 10, 76⟩,
  ⟨244, 144, 8, 10, 76⟩,
  ⟨244, 148, 8, 10, 86⟩,
  ⟨244, 160, 8, 10, 72⟩,
  ⟨244, 164, 8, 10, 82⟩,
  ⟨244, 176, 8, 10, 82⟩,
  ⟨244, 180, 8, 10, 76⟩,
  ⟨244, 192, 8, 10, 72⟩,
  ⟨244, 196, 8, 10, 82⟩,
  ⟨244, 208, 8, 10, 82⟩,
  ⟨244, 212, 8, 10, 76⟩,
  ⟨244, 224, 6, 10, 70⟩,
  ⟨244, 228, 4, 10, 66⟩,
  ⟨244, 240, 4, 10, 66⟩,
  ⟨244, 244, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range243Keys : erdos1011PriceS10A5L5Range243Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range243Domain 243 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range243Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range243Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range243 {R J : Nat}
    (hR : 243 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range243Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range243Keys erdos1011PriceS10A5L5Range243Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range243
