import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range837Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range837Table : List Erdos1011PriceWitness := [
  ⟨837, 1, 10, 6, 48⟩,
  ⟨837, 4, 10, 6, 48⟩,
  ⟨837, 5, 8, 8, 76⟩,
  ⟨837, 64, 8, 10, 50⟩,
  ⟨837, 65, 8, 10, 76⟩,
  ⟨837, 68, 8, 10, 76⟩,
  ⟨837, 69, 8, 10, 86⟩,
  ⟨837, 256, 8, 10, 50⟩,
  ⟨837, 257, 8, 10, 76⟩,
  ⟨837, 260, 8, 10, 76⟩,
  ⟨837, 261, 8, 10, 86⟩,
  ⟨837, 320, 8, 10, 72⟩,
  ⟨837, 321, 8, 10, 82⟩,
  ⟨837, 324, 8, 10, 82⟩,
  ⟨837, 325, 8, 10, 76⟩,
  ⟨837, 512, 8, 10, 50⟩,
  ⟨837, 513, 8, 10, 76⟩,
  ⟨837, 516, 8, 10, 76⟩,
  ⟨837, 517, 8, 10, 86⟩,
  ⟨837, 576, 8, 10, 72⟩,
  ⟨837, 577, 8, 10, 82⟩,
  ⟨837, 580, 8, 10, 82⟩,
  ⟨837, 581, 8, 10, 76⟩,
  ⟨837, 768, 8, 10, 72⟩,
  ⟨837, 769, 8, 10, 82⟩,
  ⟨837, 772, 8, 10, 82⟩,
  ⟨837, 773, 8, 10, 76⟩,
  ⟨837, 832, 6, 10, 70⟩,
  ⟨837, 833, 4, 10, 66⟩,
  ⟨837, 836, 4, 10, 66⟩,
  ⟨837, 837, 0, 10, 50⟩,
  ⟨838, 2, 8, 8, 46⟩,
  ⟨838, 4, 8, 8, 46⟩,
  ⟨838, 64, 8, 8, 46⟩,
  ⟨838, 66, 8, 10, 72⟩,
  ⟨838, 68, 8, 10, 72⟩,
  ⟨838, 256, 8, 8, 46⟩,
  ⟨838, 258, 8, 10, 72⟩,
  ⟨838, 260, 8, 10, 72⟩,
  ⟨838, 320, 8, 10, 70⟩,
  ⟨838, 322, 8, 10, 80⟩,
  ⟨838, 324, 8, 10, 80⟩,
  ⟨838, 512, 8, 8, 46⟩,
  ⟨838, 514, 8, 10, 72⟩,
  ⟨838, 516, 8, 10, 72⟩,
  ⟨838, 576, 8, 10, 70⟩,
  ⟨838, 578, 8, 10, 80⟩,
  ⟨838, 580, 8, 10, 80⟩,
  ⟨838, 768, 8, 10, 70⟩,
  ⟨838, 770, 8, 10, 80⟩,
  ⟨838, 772, 8, 10, 80⟩,
  ⟨838, 832, 6, 10, 74⟩,
  ⟨838, 834, 6, 10, 68⟩,
  ⟨838, 836, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L5Range837Keys : erdos1011PriceS10A5L5Range837Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range837Domain 837 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range837Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range837Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range837 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 839) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range837Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range837Keys erdos1011PriceS10A5L5Range837Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range837
