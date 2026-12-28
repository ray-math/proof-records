import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range669Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range669Table : List Erdos1011PriceWitness := [
  ⟨669, 1, 8, 6, 48⟩,
  ⟨669, 4, 8, 6, 48⟩,
  ⟨669, 5, 8, 8, 80⟩,
  ⟨669, 8, 8, 8, 48⟩,
  ⟨669, 9, 8, 8, 80⟩,
  ⟨669, 16, 8, 8, 48⟩,
  ⟨669, 20, 8, 8, 80⟩,
  ⟨669, 128, 8, 8, 48⟩,
  ⟨669, 129, 8, 8, 80⟩,
  ⟨669, 132, 8, 8, 80⟩,
  ⟨669, 133, 8, 8, 96⟩,
  ⟨669, 136, 8, 8, 80⟩,
  ⟨669, 137, 6, 8, 96⟩,
  ⟨669, 144, 8, 8, 80⟩,
  ⟨669, 148, 6, 8, 96⟩,
  ⟨669, 512, 8, 8, 48⟩,
  ⟨669, 513, 8, 8, 80⟩,
  ⟨669, 516, 8, 8, 80⟩,
  ⟨669, 517, 8, 8, 96⟩,
  ⟨669, 520, 8, 8, 80⟩,
  ⟨669, 521, 6, 8, 96⟩,
  ⟨669, 528, 8, 8, 80⟩,
  ⟨669, 532, 6, 8, 96⟩,
  ⟨669, 640, 8, 8, 80⟩,
  ⟨669, 641, 6, 8, 96⟩,
  ⟨669, 644, 6, 8, 96⟩,
  ⟨669, 645, 6, 8, 96⟩,
  ⟨669, 648, 6, 8, 90⟩,
  ⟨669, 649, 6, 8, 90⟩,
  ⟨669, 656, 6, 8, 90⟩,
  ⟨669, 660, 6, 8, 90⟩,
  ⟨670, 2, 8, 6, 48⟩,
  ⟨670, 4, 8, 8, 48⟩,
  ⟨670, 8, 8, 8, 48⟩,
  ⟨670, 10, 8, 8, 80⟩,
  ⟨670, 16, 8, 6, 48⟩,
  ⟨670, 18, 8, 8, 80⟩,
  ⟨670, 20, 8, 8, 80⟩,
  ⟨670, 128, 8, 8, 48⟩,
  ⟨670, 130, 8, 8, 80⟩,
  ⟨670, 132, 8, 8, 80⟩,
  ⟨670, 136, 8, 8, 80⟩,
  ⟨670, 138, 6, 8, 96⟩,
  ⟨670, 144, 8, 8, 80⟩,
  ⟨670, 146, 8, 8, 96⟩,
  ⟨670, 148, 6, 8, 96⟩,
  ⟨670, 512, 8, 8, 48⟩,
  ⟨670, 514, 8, 8, 80⟩,
  ⟨670, 516, 8, 8, 80⟩,
  ⟨670, 520, 8, 8, 80⟩,
  ⟨670, 522, 6, 8, 96⟩,
  ⟨670, 528, 8, 8, 80⟩,
  ⟨670, 530, 8, 8, 96⟩,
  ⟨670, 532, 6, 8, 96⟩,
  ⟨670, 640, 8, 8, 80⟩,
  ⟨670, 642, 6, 8, 96⟩,
  ⟨670, 644, 6, 8, 90⟩,
  ⟨670, 648, 6, 8, 90⟩,
  ⟨670, 650, 6, 8, 90⟩,
  ⟨670, 656, 6, 8, 96⟩,
  ⟨670, 658, 6, 8, 96⟩,
  ⟨670, 660, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range669Keys : erdos1011PriceS10A4L5Range669Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range669Domain 669 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range669Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range669Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range669 {R J : Nat}
    (hR : 669 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range669Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range669Keys erdos1011PriceS10A4L5Range669Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range669
