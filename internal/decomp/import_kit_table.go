// Code generated from the HarmonyOS SDK kit declaration files
// (ets/kits/*.d.ts) and corpus import evidence; DO NOT EDIT.

package decomp

// kitModuleDef maps one internal @ohos module request to its public SDK kit
// and the named exports the kit re-exports for that module.
type kitModuleDef struct {
	Kit     string
	Default string
	Exports []string
}

// kitModuleTable is limited to modules whose source corpus usage
// predominantly imports through the public kit.
var kitModuleTable = map[string]kitModuleDef{
	"@ohos.abilityAccessCtrl": {
		Kit:     "@kit.AbilityKit",
		Default: "abilityAccessCtrl",
		Exports: []string{"Context", "PermissionRequestResult", "Permissions", "abilityAccessCtrl"},
	},
	"@ohos.app.ability.AbilityConstant": {
		Kit:     "@kit.AbilityKit",
		Default: "AbilityConstant",
		Exports: []string{"AbilityConstant"},
	},
	"@ohos.app.ability.AbilityStage": {
		Kit:     "@kit.AbilityKit",
		Default: "AbilityStage",
		Exports: []string{"AbilityStage"},
	},
	"@ohos.app.ability.ConfigurationConstant": {
		Kit:     "@kit.AbilityKit",
		Default: "ConfigurationConstant",
		Exports: []string{"ConfigurationConstant"},
	},
	"@ohos.app.ability.ServiceExtensionAbility": {
		Kit:     "@kit.AbilityKit",
		Default: "ServiceExtensionAbility",
		Exports: []string{"ServiceExtensionAbility"},
	},
	"@ohos.app.ability.UIAbility": {
		Kit:     "@kit.AbilityKit",
		Default: "UIAbility",
		Exports: []string{"Callee", "CalleeCallback", "Caller", "OnReleaseCallback", "OnRemoteStateChangeCallback", "UIAbility"},
	},
	"@ohos.app.ability.VpnExtensionAbility": {
		Kit:     "@kit.NetworkKit",
		Default: "VpnExtensionAbility",
		Exports: []string{"VpnExtensionAbility", "VpnExtensionContext"},
	},
	"@ohos.app.ability.Want": {
		Kit:     "@kit.AbilityKit",
		Default: "Want",
		Exports: []string{"Want"},
	},
	"@ohos.app.ability.appManager": {
		Kit:     "@kit.AbilityKit",
		Default: "appManager",
		Exports: []string{"appManager"},
	},
	"@ohos.app.ability.common": {
		Kit:     "@kit.AbilityKit",
		Default: "common",
		Exports: []string{"common"},
	},
	"@ohos.app.ability.insightIntent": {
		Kit:     "@kit.AbilityKit",
		Default: "insightIntent",
		Exports: []string{"insightIntent"},
	},
	"@ohos.app.ability.wantAgent": {
		Kit:     "@kit.AbilityKit",
		Default: "wantAgent",
		Exports: []string{"WantAgent", "wantAgent"},
	},
	"@ohos.app.form.FormExtensionAbility": {
		Kit:     "@kit.FormKit",
		Default: "FormExtensionAbility",
		Exports: []string{"FormExtensionAbility"},
	},
	"@ohos.app.form.formBindingData": {
		Kit:     "@kit.FormKit",
		Default: "formBindingData",
		Exports: []string{"formBindingData"},
	},
	"@ohos.app.form.formInfo": {
		Kit:     "@kit.FormKit",
		Default: "formInfo",
		Exports: []string{"formInfo"},
	},
	"@ohos.application.BackupExtensionAbility": {
		Kit:     "@kit.CoreFileKit",
		Default: "BackupExtensionAbility",
		Exports: []string{"BackupExtensionAbility", "BundleVersion"},
	},
	"@ohos.application.NotificationSubscriberExtensionAbility": {
		Kit:     "@kit.NotificationKit",
		Default: "NotificationSubscriberExtensionAbility",
		Exports: []string{"NotificationSubscriberExtensionAbility"},
	},
	"@ohos.base": {
		Kit:     "@kit.BasicServicesKit",
		Exports: []string{"AsyncCallback", "BusinessError", "Callback", "ErrorCallback"},
	},
	"@ohos.batteryInfo": {
		Kit:     "@kit.BasicServicesKit",
		Default: "batteryInfo",
		Exports: []string{"batteryInfo"},
	},
	"@ohos.bluetooth.access": {
		Kit:     "@kit.ConnectivityKit",
		Default: "access",
		Exports: []string{"access"},
	},
	"@ohos.bluetooth.ble": {
		Kit:     "@kit.ConnectivityKit",
		Default: "ble",
		Exports: []string{"ble"},
	},
	"@ohos.buffer": {
		Kit:     "@kit.ArkTS",
		Default: "buffer",
		Exports: []string{"buffer"},
	},
	"@ohos.bundle.bundleManager": {
		Kit:     "@kit.AbilityKit",
		Default: "bundleManager",
		Exports: []string{"bundleManager"},
	},
	"@ohos.commonEventManager": {
		Kit:     "@kit.BasicServicesKit",
		Default: "commonEventManager",
		Exports: []string{"commonEventManager"},
	},
	"@ohos.display": {
		Kit:     "@kit.ArkUI",
		Default: "display",
		Exports: []string{"display"},
	},
	"@ohos.file.PhotoPickerComponent": {
		Kit:     "@kit.MediaLibraryKit",
		Exports: []string{"AnimatorParams", "BadgeConfig", "BadgeType", "BaseItemInfo", "ClickResult", "ClickType", "CurrentAlbumDeletedCallback", "DataType", "ErrorCallback", "ExceedMaxSelectedCallback", "ItemClickedNotifyCallback", "ItemDisplayRatio", "ItemInfo", "ItemType", "ItemsDeletedCallback", "MaxCountType", "MaxSelected", "MovingPhotoBadgeStateChangedCallback", "PhotoBrowserChangeStartCallback", "PhotoBrowserInfo", "PhotoBrowserRange", "PhotoBrowserUIElement", "PhotoPickerComponent", "PickerColorMode", "PickerController", "PickerError", "PickerOptions", "PickerOrientation", "PinchGridSwitchedCallback", "PreselectedInfo", "ReminderMode", "SaveMode", "ScrollStopAtEndCallback", "ScrollStopAtStartCallback", "SelectMode", "SingleLineConfig", "UpdatablePickerConfigs", "VideoPlayerState", "videoPlayStateChangedCallback"},
	},
	"@ohos.file.fileuri": {
		Kit:     "@kit.CoreFileKit",
		Default: "fileUri",
		Exports: []string{"fileUri"},
	},
	"@ohos.file.photoAccessHelper": {
		Kit:     "@kit.MediaLibraryKit",
		Default: "photoAccessHelper",
		Exports: []string{"photoAccessHelper"},
	},
	"@ohos.file.picker": {
		Kit:     "@kit.CoreFileKit",
		Default: "picker",
		Exports: []string{"picker"},
	},
	"@ohos.geoLocationManager": {
		Kit:     "@kit.LocationKit",
		Default: "geoLocationManager",
		Exports: []string{"geoLocationManager"},
	},
	"@ohos.graphics.displaySync": {
		Kit:     "@kit.ArkGraphics2D",
		Default: "displaySync",
		Exports: []string{"displaySync"},
	},
	"@ohos.hilog": {
		Kit:     "@kit.PerformanceAnalysisKit",
		Default: "hilog",
		Exports: []string{"hilog"},
	},
	"@ohos.hiviewdfx.hiAppEvent": {
		Kit:     "@kit.PerformanceAnalysisKit",
		Default: "hiAppEvent",
		Exports: []string{"hiAppEvent"},
	},
	"@ohos.inputMethod": {
		Kit:     "@kit.IMEKit",
		Default: "inputMethod",
		Exports: []string{"inputMethod"},
	},
	"@ohos.intelligentScene": {
		Kit:     "@kit.BasicServicesKit",
		Default: "intelligentScene",
		Exports: []string{"intelligentScene"},
	},
	"@ohos.multimedia.avsession": {
		Kit:     "@kit.AVSessionKit",
		Default: "avSession",
		Exports: []string{"avSession"},
	},
	"@ohos.multimedia.camera": {
		Kit:     "@kit.CameraKit",
		Default: "camera",
		Exports: []string{"camera"},
	},
	"@ohos.net.http": {
		Kit:     "@kit.NetworkKit",
		Default: "http",
		Exports: []string{"http"},
	},
	"@ohos.net.socket": {
		Kit:     "@kit.NetworkKit",
		Default: "socket",
		Exports: []string{"socket"},
	},
	"@ohos.nfc.tag": {
		Kit:     "@kit.ConnectivityKit",
		Default: "tag",
		Exports: []string{"tag"},
	},
	"@ohos.notificationExtensionSubscription": {
		Kit:     "@kit.NotificationKit",
		Default: "notificationExtensionSubscription",
		Exports: []string{"notificationExtensionSubscription"},
	},
	"@ohos.notificationManager": {
		Kit:     "@kit.NotificationKit",
		Default: "notificationManager",
		Exports: []string{"notificationManager"},
	},
	"@ohos.process": {
		Kit:     "@kit.ArkTS",
		Default: "process",
		Exports: []string{"process"},
	},
	"@ohos.reminderAgentManager": {
		Kit:     "@kit.BackgroundTasksKit",
		Default: "reminderAgentManager",
		Exports: []string{"reminderAgentManager"},
	},
	"@ohos.request": {
		Kit:     "@kit.BasicServicesKit",
		Default: "request",
		Exports: []string{"request"},
	},
	"@ohos.resourceschedule.backgroundTaskManager": {
		Kit:     "@kit.BackgroundTasksKit",
		Default: "backgroundTaskManager",
		Exports: []string{"backgroundTaskManager"},
	},
	"@ohos.scan": {
		Kit:     "@kit.BasicServicesKit",
		Default: "scan",
		Exports: []string{"scan"},
	},
	"@ohos.secureElement": {
		Kit:     "@kit.ConnectivityKit",
		Default: "omapi",
		Exports: []string{"omapi"},
	},
	"@ohos.taskpool": {
		Kit:     "@kit.ArkTS",
		Default: "taskpool",
		Exports: []string{"taskpool"},
	},
	"@ohos.usbManager": {
		Kit:     "@kit.BasicServicesKit",
		Default: "usbManager",
		Exports: []string{"usbManager"},
	},
	"@ohos.usbManager.serial": {
		Kit:     "@kit.BasicServicesKit",
		Default: "serialManager",
		Exports: []string{"serialManager"},
	},
	"@ohos.util": {
		Kit:     "@kit.ArkTS",
		Default: "util",
		Exports: []string{"util"},
	},
	"@ohos.window": {
		Kit:     "@kit.ArkUI",
		Default: "window",
		Exports: []string{"window"},
	},
}
