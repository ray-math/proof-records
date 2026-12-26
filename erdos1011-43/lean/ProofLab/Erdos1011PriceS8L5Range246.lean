import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range246Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range246Table : List Erdos1011PriceWitness := [
  ⟨246, 2, 4, 2, 30⟩,
  ⟨246, 4, 4, 2, 30⟩,
  ⟨246, 16, 4, 0, 28⟩,
  ⟨246, 18, 4, 2, 46⟩,
  ⟨246, 20, 4, 2, 46⟩,
  ⟨246, 32, 4, 4, 30⟩,
  ⟨246, 34, 4, 4, 48⟩,
  ⟨246, 36, 4, 4, 48⟩,
  ⟨246, 48, 4, 4, 46⟩,
  ⟨246, 50, 3, 5, 58⟩,
  ⟨246, 52, 3, 5, 58⟩,
  ⟨246, 64, 4, 4, 30⟩,
  ⟨246, 66, 4, 4, 48⟩,
  ⟨246, 68, 4, 4, 48⟩,
  ⟨246, 80, 4, 4, 46⟩,
  ⟨246, 82, 3, 5, 58⟩,
  ⟨246, 84, 3, 5, 58⟩,
  ⟨246, 96, 3, 6, 46⟩,
  ⟨246, 98, 2, 8, 54⟩,
  ⟨246, 100, 2, 8, 54⟩,
  ⟨246, 112, 3, 6, 55⟩,
  ⟨246, 114, 2, 8, 60⟩,
  ⟨246, 116, 2, 8, 60⟩,
  ⟨246, 128, 4, 4, 30⟩,
  ⟨246, 130, 4, 4, 48⟩,
  ⟨246, 132, 4, 4, 48⟩,
  ⟨246, 144, 4, 4, 46⟩,
  ⟨246, 146, 3, 5, 58⟩,
  ⟨246, 148, 3, 5, 58⟩,
  ⟨246, 160, 3, 6, 46⟩,
  ⟨246, 162, 2, 8, 54⟩,
  ⟨246, 164, 2, 8, 54⟩,
  ⟨246, 176, 3, 6, 55⟩,
  ⟨246, 178, 2, 8, 60⟩,
  ⟨246, 180, 2, 8, 60⟩,
  ⟨246, 192, 3, 6, 46⟩,
  ⟨246, 194, 2, 8, 54⟩,
  ⟨246, 196, 2, 8, 54⟩,
  ⟨246, 208, 3, 6, 55⟩,
  ⟨246, 210, 2, 8, 60⟩,
  ⟨246, 212, 2, 8, 60⟩,
  ⟨246, 224, 2, 8, 48⟩,
  ⟨246, 226, 0, 10, 52⟩,
  ⟨246, 228, 0, 10, 52⟩,
  ⟨246, 240, 0, 10, 52⟩,
  ⟨246, 242, 0, 8, 56⟩,
  ⟨246, 244, 0, 8, 56⟩]

theorem erdos1011PriceS8L5Range246Keys : erdos1011PriceS8L5Range246Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range246Domain 246 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range246Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range246Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range246 {R J : Nat}
    (hR : 246 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range246Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range246Keys erdos1011PriceS8L5Range246Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range246
