import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range627Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range627Table : List Erdos1011PriceWitness := [
  ⟨627, 1, 8, 8, 48⟩,
  ⟨627, 2, 8, 6, 48⟩,
  ⟨627, 16, 8, 6, 48⟩,
  ⟨627, 18, 6, 8, 80⟩,
  ⟨627, 32, 8, 8, 48⟩,
  ⟨627, 33, 6, 8, 76⟩,
  ⟨627, 34, 6, 8, 78⟩,
  ⟨627, 48, 6, 8, 78⟩,
  ⟨627, 50, 6, 8, 90⟩,
  ⟨627, 64, 8, 8, 48⟩,
  ⟨627, 65, 6, 8, 76⟩,
  ⟨627, 66, 6, 8, 78⟩,
  ⟨627, 80, 6, 8, 78⟩,
  ⟨627, 82, 6, 8, 90⟩,
  ⟨627, 96, 6, 8, 76⟩,
  ⟨627, 97, 6, 8, 86⟩,
  ⟨627, 98, 6, 8, 88⟩,
  ⟨627, 112, 6, 8, 88⟩,
  ⟨627, 114, 6, 8, 88⟩,
  ⟨627, 512, 8, 8, 48⟩,
  ⟨627, 513, 6, 8, 76⟩,
  ⟨627, 514, 6, 8, 78⟩,
  ⟨627, 528, 6, 8, 78⟩,
  ⟨627, 530, 6, 8, 90⟩,
  ⟨627, 544, 6, 8, 76⟩,
  ⟨627, 545, 6, 8, 86⟩,
  ⟨627, 546, 6, 8, 88⟩,
  ⟨627, 560, 6, 8, 88⟩,
  ⟨627, 562, 6, 8, 88⟩,
  ⟨627, 576, 6, 8, 76⟩,
  ⟨627, 577, 6, 8, 86⟩,
  ⟨627, 578, 6, 8, 88⟩,
  ⟨627, 592, 6, 8, 88⟩,
  ⟨627, 594, 6, 8, 88⟩,
  ⟨627, 608, 6, 8, 86⟩,
  ⟨627, 609, 4, 8, 84⟩,
  ⟨627, 610, 6, 8, 86⟩,
  ⟨627, 624, 6, 8, 86⟩,
  ⟨628, 4, 8, 6, 40⟩,
  ⟨628, 16, 8, 6, 40⟩,
  ⟨628, 20, 8, 8, 64⟩,
  ⟨628, 32, 8, 8, 40⟩,
  ⟨628, 36, 8, 8, 64⟩,
  ⟨628, 48, 8, 8, 64⟩,
  ⟨628, 52, 8, 8, 72⟩,
  ⟨628, 64, 8, 8, 40⟩,
  ⟨628, 68, 8, 8, 64⟩,
  ⟨628, 80, 8, 8, 64⟩,
  ⟨628, 84, 8, 8, 72⟩,
  ⟨628, 96, 8, 8, 64⟩,
  ⟨628, 100, 8, 8, 72⟩,
  ⟨628, 112, 8, 8, 72⟩,
  ⟨628, 116, 8, 8, 64⟩,
  ⟨628, 512, 8, 8, 40⟩,
  ⟨628, 516, 8, 8, 64⟩,
  ⟨628, 528, 8, 8, 64⟩,
  ⟨628, 532, 8, 8, 72⟩,
  ⟨628, 544, 8, 8, 64⟩,
  ⟨628, 548, 8, 8, 72⟩,
  ⟨628, 560, 8, 8, 72⟩,
  ⟨628, 564, 8, 8, 64⟩,
  ⟨628, 576, 8, 8, 64⟩,
  ⟨628, 580, 8, 8, 72⟩,
  ⟨628, 592, 8, 8, 72⟩,
  ⟨628, 596, 8, 8, 64⟩,
  ⟨628, 608, 6, 8, 64⟩,
  ⟨628, 612, 4, 8, 58⟩,
  ⟨628, 624, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range627Keys : erdos1011PriceS10A4L5Range627Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range627Domain 627 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range627Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range627Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range627 {R J : Nat}
    (hR : 627 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range627Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range627Keys erdos1011PriceS10A4L5Range627Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range627
