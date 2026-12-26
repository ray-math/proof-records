import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range235Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 4, 2, 30⟩,
  ⟨235, 2, 4, 2, 30⟩,
  ⟨235, 8, 4, 0, 28⟩,
  ⟨235, 9, 4, 2, 46⟩,
  ⟨235, 10, 4, 2, 46⟩,
  ⟨235, 32, 4, 4, 30⟩,
  ⟨235, 33, 4, 4, 48⟩,
  ⟨235, 34, 4, 4, 48⟩,
  ⟨235, 40, 4, 4, 46⟩,
  ⟨235, 41, 3, 5, 58⟩,
  ⟨235, 42, 3, 5, 58⟩,
  ⟨235, 64, 4, 4, 30⟩,
  ⟨235, 65, 4, 4, 48⟩,
  ⟨235, 66, 4, 4, 48⟩,
  ⟨235, 72, 4, 4, 46⟩,
  ⟨235, 73, 3, 5, 58⟩,
  ⟨235, 74, 3, 5, 58⟩,
  ⟨235, 96, 3, 6, 46⟩,
  ⟨235, 97, 2, 8, 54⟩,
  ⟨235, 98, 2, 8, 54⟩,
  ⟨235, 104, 3, 6, 55⟩,
  ⟨235, 105, 2, 8, 60⟩,
  ⟨235, 106, 2, 8, 60⟩,
  ⟨235, 128, 4, 4, 30⟩,
  ⟨235, 129, 4, 4, 48⟩,
  ⟨235, 130, 4, 4, 48⟩,
  ⟨235, 136, 4, 4, 46⟩,
  ⟨235, 137, 3, 5, 58⟩,
  ⟨235, 138, 3, 5, 58⟩,
  ⟨235, 160, 3, 6, 46⟩,
  ⟨235, 161, 2, 8, 54⟩,
  ⟨235, 162, 2, 8, 54⟩,
  ⟨235, 168, 3, 6, 55⟩,
  ⟨235, 169, 2, 8, 60⟩,
  ⟨235, 170, 2, 8, 60⟩,
  ⟨235, 192, 3, 6, 46⟩,
  ⟨235, 193, 2, 8, 54⟩,
  ⟨235, 194, 2, 8, 54⟩,
  ⟨235, 200, 3, 6, 55⟩,
  ⟨235, 201, 2, 8, 60⟩,
  ⟨235, 202, 2, 8, 60⟩,
  ⟨235, 224, 2, 8, 48⟩,
  ⟨235, 225, 0, 10, 52⟩,
  ⟨235, 226, 0, 10, 52⟩,
  ⟨235, 232, 0, 10, 52⟩,
  ⟨235, 233, 0, 8, 56⟩,
  ⟨235, 234, 0, 8, 56⟩,
  ⟨236, 4, 4, 4, 26⟩,
  ⟨236, 8, 4, 4, 26⟩,
  ⟨236, 32, 4, 4, 26⟩,
  ⟨236, 36, 4, 6, 40⟩,
  ⟨236, 40, 4, 6, 40⟩,
  ⟨236, 64, 4, 4, 26⟩,
  ⟨236, 68, 4, 6, 40⟩,
  ⟨236, 72, 4, 6, 40⟩,
  ⟨236, 96, 4, 6, 40⟩,
  ⟨236, 100, 3, 7, 50⟩,
  ⟨236, 104, 3, 7, 50⟩,
  ⟨236, 128, 4, 4, 26⟩,
  ⟨236, 132, 4, 6, 40⟩,
  ⟨236, 136, 4, 6, 40⟩,
  ⟨236, 160, 4, 6, 40⟩,
  ⟨236, 164, 3, 7, 50⟩,
  ⟨236, 168, 3, 7, 50⟩,
  ⟨236, 192, 4, 6, 40⟩,
  ⟨236, 196, 3, 7, 50⟩,
  ⟨236, 200, 3, 7, 50⟩,
  ⟨236, 224, 2, 8, 46⟩,
  ⟨236, 228, 0, 10, 50⟩,
  ⟨236, 232, 0, 10, 50⟩]

theorem erdos1011PriceS8L5Range235Keys : erdos1011PriceS8L5Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range235Domain 235 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 237) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range235Keys erdos1011PriceS8L5Range235Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range235
