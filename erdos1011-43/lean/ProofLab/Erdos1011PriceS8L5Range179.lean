import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range179Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 6, 6, 30⟩,
  ⟨179, 2, 6, 4, 30⟩,
  ⟨179, 16, 6, 4, 30⟩,
  ⟨179, 18, 4, 6, 48⟩,
  ⟨179, 32, 6, 6, 30⟩,
  ⟨179, 33, 4, 6, 48⟩,
  ⟨179, 34, 4, 6, 48⟩,
  ⟨179, 48, 4, 6, 48⟩,
  ⟨179, 50, 4, 6, 56⟩,
  ⟨179, 128, 6, 6, 30⟩,
  ⟨179, 129, 4, 6, 48⟩,
  ⟨179, 130, 4, 6, 48⟩,
  ⟨179, 144, 4, 6, 48⟩,
  ⟨179, 146, 4, 6, 56⟩,
  ⟨179, 160, 4, 6, 48⟩,
  ⟨179, 161, 3, 8, 56⟩,
  ⟨179, 162, 4, 8, 56⟩,
  ⟨179, 176, 4, 8, 56⟩,
  ⟨179, 178, 4, 8, 58⟩,
  ⟨180, 4, 8, 4, 30⟩,
  ⟨180, 16, 8, 4, 30⟩,
  ⟨180, 20, 6, 6, 44⟩,
  ⟨180, 32, 6, 8, 30⟩,
  ⟨180, 36, 6, 8, 44⟩,
  ⟨180, 48, 6, 8, 44⟩,
  ⟨180, 52, 6, 8, 46⟩,
  ⟨180, 128, 6, 8, 30⟩,
  ⟨180, 132, 6, 8, 44⟩,
  ⟨180, 144, 6, 8, 44⟩,
  ⟨180, 148, 6, 8, 46⟩,
  ⟨180, 160, 4, 8, 40⟩,
  ⟨180, 164, 2, 8, 44⟩,
  ⟨180, 176, 2, 8, 44⟩,
  ⟨180, 180, 0, 10, 40⟩,
  ⟨181, 1, 6, 4, 34⟩,
  ⟨181, 4, 6, 2, 32⟩,
  ⟨181, 5, 6, 4, 52⟩,
  ⟨181, 16, 6, 4, 34⟩,
  ⟨181, 20, 6, 4, 52⟩,
  ⟨181, 32, 6, 6, 34⟩,
  ⟨181, 33, 4, 6, 52⟩,
  ⟨181, 36, 4, 6, 52⟩,
  ⟨181, 37, 4, 6, 60⟩,
  ⟨181, 48, 4, 6, 52⟩,
  ⟨181, 52, 4, 6, 60⟩,
  ⟨181, 128, 6, 6, 34⟩,
  ⟨181, 129, 4, 6, 52⟩,
  ⟨181, 132, 4, 6, 52⟩,
  ⟨181, 133, 4, 6, 60⟩,
  ⟨181, 144, 4, 6, 52⟩,
  ⟨181, 148, 4, 6, 60⟩,
  ⟨181, 160, 4, 8, 46⟩,
  ⟨181, 161, 2, 8, 52⟩,
  ⟨181, 164, 2, 8, 54⟩,
  ⟨181, 165, 2, 8, 54⟩,
  ⟨181, 176, 2, 8, 52⟩,
  ⟨181, 180, 2, 8, 54⟩,
  ⟨182, 2, 6, 4, 34⟩,
  ⟨182, 4, 6, 4, 34⟩,
  ⟨182, 16, 6, 2, 32⟩,
  ⟨182, 18, 6, 4, 52⟩,
  ⟨182, 20, 6, 4, 52⟩,
  ⟨182, 32, 6, 6, 34⟩,
  ⟨182, 34, 4, 6, 52⟩,
  ⟨182, 36, 4, 6, 52⟩,
  ⟨182, 48, 4, 6, 52⟩,
  ⟨182, 50, 4, 6, 60⟩,
  ⟨182, 52, 4, 6, 60⟩,
  ⟨182, 128, 6, 6, 34⟩,
  ⟨182, 130, 4, 6, 52⟩,
  ⟨182, 132, 4, 6, 52⟩,
  ⟨182, 144, 4, 6, 52⟩,
  ⟨182, 146, 4, 6, 60⟩,
  ⟨182, 148, 4, 6, 60⟩,
  ⟨182, 160, 4, 8, 46⟩,
  ⟨182, 162, 2, 8, 52⟩,
  ⟨182, 164, 2, 8, 52⟩,
  ⟨182, 176, 2, 8, 54⟩,
  ⟨182, 178, 2, 8, 54⟩,
  ⟨182, 180, 2, 8, 54⟩]

theorem erdos1011PriceS8L5Range179Keys : erdos1011PriceS8L5Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range179Domain 179 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range179Keys erdos1011PriceS8L5Range179Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range179
