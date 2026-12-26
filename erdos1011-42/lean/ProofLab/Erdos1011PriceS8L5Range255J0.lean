import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range255J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS8L5Range255J0Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 2, 2, 16⟩,
  ⟨255, 2, 2, 2, 16⟩,
  ⟨255, 4, 2, 2, 16⟩,
  ⟨255, 5, 2, 4, 32⟩,
  ⟨255, 8, 2, 2, 16⟩,
  ⟨255, 9, 2, 4, 32⟩,
  ⟨255, 10, 2, 4, 32⟩,
  ⟨255, 16, 2, 2, 16⟩,
  ⟨255, 18, 2, 4, 32⟩,
  ⟨255, 20, 2, 4, 32⟩,
  ⟨255, 32, 2, 2, 16⟩,
  ⟨255, 33, 2, 4, 32⟩,
  ⟨255, 34, 2, 4, 32⟩,
  ⟨255, 36, 2, 4, 32⟩,
  ⟨255, 37, 2, 6, 48⟩,
  ⟨255, 40, 2, 4, 32⟩,
  ⟨255, 41, 2, 6, 48⟩,
  ⟨255, 42, 2, 6, 48⟩,
  ⟨255, 48, 2, 4, 32⟩,
  ⟨255, 50, 2, 6, 48⟩,
  ⟨255, 52, 2, 6, 48⟩,
  ⟨255, 64, 2, 2, 16⟩,
  ⟨255, 65, 2, 4, 32⟩,
  ⟨255, 66, 2, 4, 32⟩,
  ⟨255, 68, 2, 4, 32⟩,
  ⟨255, 69, 2, 6, 48⟩,
  ⟨255, 72, 2, 4, 32⟩,
  ⟨255, 73, 2, 6, 48⟩,
  ⟨255, 74, 2, 6, 48⟩,
  ⟨255, 80, 2, 4, 32⟩,
  ⟨255, 82, 2, 6, 48⟩,
  ⟨255, 84, 2, 6, 48⟩,
  ⟨255, 96, 2, 4, 32⟩,
  ⟨255, 97, 2, 6, 48⟩,
  ⟨255, 98, 2, 6, 48⟩,
  ⟨255, 100, 2, 6, 48⟩,
  ⟨255, 101, 2, 6, 60⟩,
  ⟨255, 104, 2, 6, 48⟩,
  ⟨255, 105, 2, 6, 60⟩,
  ⟨255, 106, 2, 6, 60⟩,
  ⟨255, 112, 2, 6, 48⟩,
  ⟨255, 114, 2, 6, 60⟩,
  ⟨255, 116, 2, 6, 60⟩,
  ⟨255, 128, 2, 2, 16⟩,
  ⟨255, 129, 2, 4, 32⟩,
  ⟨255, 130, 2, 4, 32⟩,
  ⟨255, 132, 2, 4, 32⟩,
  ⟨255, 133, 2, 6, 48⟩,
  ⟨255, 136, 2, 4, 32⟩,
  ⟨255, 137, 2, 6, 48⟩,
  ⟨255, 138, 2, 6, 48⟩,
  ⟨255, 144, 2, 4, 32⟩,
  ⟨255, 146, 2, 6, 48⟩,
  ⟨255, 148, 2, 6, 48⟩,
  ⟨255, 160, 2, 4, 32⟩,
  ⟨255, 161, 2, 6, 48⟩,
  ⟨255, 162, 2, 6, 48⟩,
  ⟨255, 164, 2, 6, 48⟩,
  ⟨255, 165, 2, 6, 60⟩,
  ⟨255, 168, 2, 6, 48⟩,
  ⟨255, 169, 2, 6, 60⟩,
  ⟨255, 170, 2, 6, 60⟩,
  ⟨255, 176, 2, 6, 48⟩,
  ⟨255, 178, 2, 6, 60⟩,
  ⟨255, 180, 2, 6, 60⟩,
  ⟨255, 192, 2, 4, 32⟩,
  ⟨255, 193, 2, 6, 48⟩,
  ⟨255, 194, 2, 6, 48⟩,
  ⟨255, 196, 2, 6, 48⟩,
  ⟨255, 197, 2, 6, 60⟩,
  ⟨255, 200, 2, 6, 48⟩,
  ⟨255, 201, 2, 6, 60⟩,
  ⟨255, 202, 2, 6, 60⟩,
  ⟨255, 208, 2, 6, 48⟩,
  ⟨255, 210, 2, 6, 60⟩,
  ⟨255, 212, 2, 6, 60⟩,
  ⟨255, 224, 2, 6, 48⟩,
  ⟨255, 225, 0, 10, 60⟩,
  ⟨255, 226, 0, 10, 60⟩,
  ⟨255, 228, 0, 10, 60⟩]

theorem erdos1011PriceS8L5Range255J0Keys : erdos1011PriceS8L5Range255J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range255J0Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range255J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range255J0Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range255J0 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS8L5Range255J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range255J0Keys erdos1011PriceS8L5Range255J0Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range255J0
