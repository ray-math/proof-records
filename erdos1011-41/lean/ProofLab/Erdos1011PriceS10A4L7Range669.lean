import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range669Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range669Table : List Erdos1011PriceWitness := [
  ⟨669, 1, 8, 4, 46⟩,
  ⟨669, 4, 8, 6, 46⟩,
  ⟨669, 5, 6, 6, 76⟩,
  ⟨669, 8, 6, 8, 48⟩,
  ⟨669, 9, 6, 8, 74⟩,
  ⟨669, 16, 8, 6, 48⟩,
  ⟨669, 17, 6, 6, 74⟩,
  ⟨669, 20, 6, 6, 76⟩,
  ⟨669, 21, 6, 8, 90⟩,
  ⟨669, 128, 6, 8, 48⟩,
  ⟨669, 129, 6, 8, 74⟩,
  ⟨669, 132, 6, 8, 74⟩,
  ⟨669, 133, 6, 8, 88⟩,
  ⟨669, 136, 6, 8, 70⟩,
  ⟨669, 137, 6, 8, 84⟩,
  ⟨669, 144, 6, 8, 72⟩,
  ⟨669, 145, 6, 8, 86⟩,
  ⟨669, 148, 6, 8, 86⟩,
  ⟨669, 149, 6, 8, 88⟩,
  ⟨669, 512, 6, 8, 48⟩,
  ⟨669, 513, 6, 8, 74⟩,
  ⟨669, 516, 6, 8, 74⟩,
  ⟨669, 517, 6, 8, 88⟩,
  ⟨669, 520, 6, 8, 70⟩,
  ⟨669, 521, 6, 8, 84⟩,
  ⟨669, 528, 6, 8, 72⟩,
  ⟨669, 529, 6, 8, 86⟩,
  ⟨669, 532, 6, 8, 86⟩,
  ⟨669, 533, 6, 8, 88⟩,
  ⟨669, 640, 6, 8, 70⟩,
  ⟨669, 641, 6, 8, 84⟩,
  ⟨669, 644, 6, 8, 84⟩,
  ⟨669, 645, 6, 8, 86⟩,
  ⟨669, 648, 4, 8, 76⟩,
  ⟨669, 649, 4, 8, 78⟩,
  ⟨669, 656, 6, 8, 82⟩,
  ⟨669, 657, 6, 8, 84⟩,
  ⟨669, 660, 4, 8, 84⟩,
  ⟨670, 2, 6, 6, 44⟩,
  ⟨670, 4, 6, 6, 44⟩,
  ⟨670, 8, 6, 6, 44⟩,
  ⟨670, 10, 6, 8, 70⟩,
  ⟨670, 16, 6, 6, 44⟩,
  ⟨670, 18, 6, 6, 70⟩,
  ⟨670, 20, 6, 8, 70⟩,
  ⟨670, 128, 6, 6, 44⟩,
  ⟨670, 130, 6, 8, 70⟩,
  ⟨670, 132, 6, 8, 68⟩,
  ⟨670, 136, 6, 8, 68⟩,
  ⟨670, 138, 6, 8, 82⟩,
  ⟨670, 144, 6, 8, 70⟩,
  ⟨670, 146, 6, 8, 84⟩,
  ⟨670, 148, 6, 8, 82⟩,
  ⟨670, 512, 6, 6, 44⟩,
  ⟨670, 514, 6, 8, 70⟩,
  ⟨670, 516, 6, 8, 68⟩,
  ⟨670, 520, 6, 8, 68⟩,
  ⟨670, 522, 6, 8, 82⟩,
  ⟨670, 528, 6, 8, 70⟩,
  ⟨670, 530, 6, 8, 84⟩,
  ⟨670, 532, 6, 8, 82⟩,
  ⟨670, 640, 6, 8, 68⟩,
  ⟨670, 642, 6, 8, 82⟩,
  ⟨670, 644, 4, 8, 80⟩,
  ⟨670, 648, 4, 8, 80⟩,
  ⟨670, 650, 4, 8, 80⟩,
  ⟨670, 656, 6, 8, 82⟩,
  ⟨670, 658, 6, 8, 84⟩,
  ⟨670, 660, 4, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range669Keys : erdos1011PriceS10A4L7Range669Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range669Domain 669 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range669Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range669Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range669 {R J : Nat}
    (hR : 669 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range669Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range669Keys erdos1011PriceS10A4L7Range669Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range669
