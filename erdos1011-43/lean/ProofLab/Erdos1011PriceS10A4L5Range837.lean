import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range837Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range837Table : List Erdos1011PriceWitness := [
  ⟨837, 1, 8, 6, 40⟩,
  ⟨837, 4, 8, 6, 40⟩,
  ⟨837, 5, 8, 8, 64⟩,
  ⟨837, 64, 8, 8, 40⟩,
  ⟨837, 65, 8, 8, 64⟩,
  ⟨837, 68, 8, 8, 64⟩,
  ⟨837, 69, 8, 8, 72⟩,
  ⟨837, 256, 8, 8, 40⟩,
  ⟨837, 257, 8, 8, 64⟩,
  ⟨837, 260, 8, 8, 64⟩,
  ⟨837, 261, 8, 8, 72⟩,
  ⟨837, 320, 8, 8, 64⟩,
  ⟨837, 321, 8, 8, 72⟩,
  ⟨837, 324, 8, 8, 72⟩,
  ⟨837, 325, 8, 8, 64⟩,
  ⟨837, 512, 8, 8, 40⟩,
  ⟨837, 513, 8, 8, 64⟩,
  ⟨837, 516, 8, 8, 64⟩,
  ⟨837, 517, 8, 8, 72⟩,
  ⟨837, 576, 8, 8, 64⟩,
  ⟨837, 577, 8, 8, 72⟩,
  ⟨837, 580, 8, 8, 72⟩,
  ⟨837, 581, 8, 8, 64⟩,
  ⟨837, 768, 8, 8, 64⟩,
  ⟨837, 769, 8, 8, 72⟩,
  ⟨837, 772, 8, 8, 72⟩,
  ⟨837, 773, 8, 8, 64⟩,
  ⟨837, 832, 6, 8, 64⟩,
  ⟨837, 833, 4, 8, 58⟩,
  ⟨837, 836, 4, 8, 58⟩,
  ⟨838, 2, 8, 8, 40⟩,
  ⟨838, 4, 8, 8, 40⟩,
  ⟨838, 64, 8, 8, 40⟩,
  ⟨838, 66, 8, 8, 64⟩,
  ⟨838, 68, 8, 8, 64⟩,
  ⟨838, 256, 8, 8, 40⟩,
  ⟨838, 258, 8, 8, 64⟩,
  ⟨838, 260, 8, 8, 64⟩,
  ⟨838, 320, 8, 8, 64⟩,
  ⟨838, 322, 8, 8, 72⟩,
  ⟨838, 324, 8, 8, 72⟩,
  ⟨838, 512, 8, 8, 40⟩,
  ⟨838, 514, 8, 8, 64⟩,
  ⟨838, 516, 8, 8, 64⟩,
  ⟨838, 576, 8, 8, 64⟩,
  ⟨838, 578, 8, 8, 72⟩,
  ⟨838, 580, 8, 8, 72⟩,
  ⟨838, 768, 8, 8, 64⟩,
  ⟨838, 770, 8, 8, 72⟩,
  ⟨838, 772, 8, 8, 72⟩,
  ⟨838, 832, 6, 8, 68⟩,
  ⟨838, 834, 6, 8, 60⟩,
  ⟨838, 836, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range837Keys : erdos1011PriceS10A4L5Range837Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range837Domain 837 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range837Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range837Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range837 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 839) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range837Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range837Keys erdos1011PriceS10A4L5Range837Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range837
