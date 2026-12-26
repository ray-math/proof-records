import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range220Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range220Table : List Erdos1011PriceWitness := [
  ⟨220, 4, 6, 4, 30⟩,
  ⟨220, 8, 6, 6, 30⟩,
  ⟨220, 16, 6, 4, 30⟩,
  ⟨220, 20, 4, 6, 48⟩,
  ⟨220, 64, 6, 6, 30⟩,
  ⟨220, 68, 4, 6, 48⟩,
  ⟨220, 72, 4, 6, 48⟩,
  ⟨220, 80, 4, 6, 48⟩,
  ⟨220, 84, 4, 6, 56⟩,
  ⟨220, 128, 6, 6, 30⟩,
  ⟨220, 132, 4, 6, 48⟩,
  ⟨220, 136, 4, 6, 48⟩,
  ⟨220, 144, 4, 6, 48⟩,
  ⟨220, 148, 4, 6, 56⟩,
  ⟨220, 192, 4, 6, 48⟩,
  ⟨220, 196, 4, 8, 56⟩,
  ⟨220, 200, 3, 8, 56⟩,
  ⟨220, 208, 4, 8, 56⟩,
  ⟨220, 212, 4, 8, 58⟩,
  ⟨221, 1, 4, 2, 32⟩,
  ⟨221, 4, 4, 2, 32⟩,
  ⟨221, 5, 4, 4, 50⟩,
  ⟨221, 8, 4, 4, 32⟩,
  ⟨221, 9, 4, 4, 50⟩,
  ⟨221, 16, 4, 4, 32⟩,
  ⟨221, 20, 4, 4, 50⟩,
  ⟨221, 64, 4, 4, 32⟩,
  ⟨221, 65, 4, 4, 50⟩,
  ⟨221, 68, 4, 4, 50⟩,
  ⟨221, 69, 4, 6, 62⟩,
  ⟨221, 72, 4, 6, 50⟩,
  ⟨221, 73, 4, 6, 62⟩,
  ⟨221, 80, 4, 6, 50⟩,
  ⟨221, 84, 4, 6, 62⟩,
  ⟨221, 128, 4, 4, 32⟩,
  ⟨221, 129, 4, 4, 50⟩,
  ⟨221, 132, 4, 4, 50⟩,
  ⟨221, 133, 4, 6, 62⟩,
  ⟨221, 136, 4, 6, 50⟩,
  ⟨221, 137, 4, 6, 62⟩,
  ⟨221, 144, 4, 6, 50⟩,
  ⟨221, 148, 4, 6, 62⟩,
  ⟨221, 192, 4, 6, 50⟩,
  ⟨221, 193, 3, 7, 61⟩,
  ⟨221, 196, 3, 7, 61⟩,
  ⟨221, 197, 2, 8, 66⟩,
  ⟨221, 200, 2, 8, 60⟩,
  ⟨221, 201, 2, 8, 64⟩,
  ⟨221, 208, 2, 8, 60⟩,
  ⟨221, 212, 2, 8, 64⟩]

theorem erdos1011PriceS8L5Range220Keys : erdos1011PriceS8L5Range220Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range220Domain 220 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range220Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range220Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range220 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range220Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range220Keys erdos1011PriceS8L5Range220Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range220
